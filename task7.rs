//! Задача 7: Построение митеров, преобразование Цейтина и проверка через SAT (DPLL).
//!
//! Без внешних зависимостей. Запуск:
//!   rustc -O task7_miter_sat.rs -o task7_miter_sat && ./task7_miter_sat

use std::collections::BTreeMap;
use std::fs;

type Clause = Vec<i32>;
type Cnf = Vec<Clause>;

struct TseitinBuilder {
    next_var: i32,
    clauses: Cnf,
}

impl TseitinBuilder {
    fn new() -> Self {
        Self {
            next_var: 1,
            clauses: Vec::new(),
        }
    }

    fn new_var(&mut self) -> i32 {
        let v = self.next_var;
        self.next_var += 1;
        v
    }

    fn add_clause(&mut self, lits: Clause) {
        self.clauses.push(lits);
    }

    /// z <-> (a XOR b): 4 дизъюнкта по 3 литерала.
    fn add_xor(&mut self, a: i32, b: i32) -> i32 {
        let z = self.new_var();
        self.add_clause(vec![-a, -b, -z]);
        self.add_clause(vec![a, b, -z]);
        self.add_clause(vec![a, -b, z]);
        self.add_clause(vec![-a, b, z]);
        z
    }

    /// z <-> (a AND b): 3 дизъюнкта.
    fn add_and(&mut self, a: i32, b: i32) -> i32 {
        let z = self.new_var();
        self.add_clause(vec![-z, a]);
        self.add_clause(vec![-z, b]);
        self.add_clause(vec![-a, -b, z]);
        z
    }

    /// z <-> OR(lits).
    fn add_or_many(&mut self, lits: &[i32]) -> i32 {
        let z = self.new_var();
        for &l in lits {
            self.add_clause(vec![-l, z]);
        }
        let mut back = vec![-z];
        back.extend_from_slice(lits);
        self.add_clause(back);
        z
    }

    /// z <-> a.
    fn add_buf(&mut self, a: i32) -> i32 {
        let z = self.new_var();
        self.add_clause(vec![-a, z]);
        self.add_clause(vec![a, -z]);
        z
    }

    /// z <-> 0.
    fn add_zero(&mut self) -> i32 {
        let z = self.new_var();
        self.add_clause(vec![-z]);
        z
    }
}

/// Строит КНФ Цейтина для митера.
/// Возвращает: (переменные_x_от_LSB_до_MSB, num_vars, clauses).
fn build_miter_cnf(n: usize, fixed: bool) -> (Vec<i32>, usize, Cnf) {
    let mut tb = TseitinBuilder::new();
    let x: Vec<i32> = (0..n).map(|_| tb.new_var()).collect();

    // lhs = (x << 1) >> 1: y[i] = x[i] для i = 0..n-2, y[n-1] = 0
    let mut lhs: Vec<i32> = (0..n - 1).map(|i| tb.add_buf(x[i])).collect();
    lhs.push(tb.add_zero());

    let rhs: Vec<i32> = if !fixed {
        // rhs = x
        x.clone()
    } else {
        // rhs = x & ((1 << (n - 1)) - 1): маска 011...1
        let mut r = Vec::with_capacity(n);
        for i in 0..n {
            let c = tb.new_var();
            if i < n - 1 {
                tb.add_clause(vec![c]);
            } else {
                tb.add_clause(vec![-c]);
            }
            r.push(tb.add_and(x[i], c));
        }
        r
    };

    let diffs: Vec<i32> = (0..n).map(|i| tb.add_xor(lhs[i], rhs[i])).collect();
    let miter = tb.add_or_many(&diffs);
    tb.add_clause(vec![miter]); // требуем различие (miter = 1)
    (x, (tb.next_var - 1) as usize, tb.clauses)
}

fn to_dimacs(num_vars: usize, clauses: &Cnf) -> String {
    let mut out = format!("p cnf {} {}\n", num_vars, clauses.len());
    for cl in clauses {
        for &lit in cl {
            out.push_str(&format!("{} ", lit));
        }
        out.push_str("0\n");
    }
    out
}

fn simplify(clauses: &Cnf, lit: i32) -> Option<Cnf> {
    let mut res = Vec::with_capacity(clauses.len());
    for cl in clauses {
        if cl.contains(&lit) {
            continue;
        }
        if cl.contains(&(-lit)) {
            let reduced: Clause = cl.iter().copied().filter(|&x| x != -lit).collect();
            if reduced.is_empty() {
                return None;
            }
            res.push(reduced);
        } else {
            res.push(cl.clone());
        }
    }
    Some(res)
}

fn dpll(mut clauses: Cnf, mut assign: BTreeMap<i32, bool>) -> Option<BTreeMap<i32, bool>> {
    loop {
        let unit = clauses.iter().find(|c| c.len() == 1).map(|c| c[0]);
        let Some(lit) = unit else {
            break;
        };
        let var = lit.abs();
        let val = lit > 0;
        if let Some(&prev) = assign.get(&var) {
            if prev != val {
                return None;
            }
        }
        assign.insert(var, val);
        clauses = simplify(&clauses, lit)?;
    }
    if clauses.is_empty() {
        return Some(assign);
    }
    let var = clauses.iter().min_by_key(|c| c.len()).unwrap()[0].abs();
    for val in [true, false] {
        let lit = if val { var } else { -var };
        if let Some(sub) = simplify(&clauses, lit) {
            let mut next_asg = assign.clone();
            next_asg.insert(var, val);
            if let Some(ans) = dpll(sub, next_asg) {
                return Some(ans);
            }
        }
    }
    None
}

fn main() {
    let n = 4;

    // 1. Первый митер: (x << 1) >> 1 vs x
    let (x1, nv1, cl1) = build_miter_cnf(n, false);
    fs::write("miter1_n4.cnf", to_dimacs(nv1, &cl1)).expect("не удалось записать miter1_n4.cnf");
    println!(
        "Митер 1 ((x << 1) >> 1 vs x) при n={}: {} переменных, {} дизъюнктов",
        n,
        nv1,
        cl1.len()
    );
    if let Some(sol) = dpll(cl1, BTreeMap::new()) {
        let bits: String = x1
            .iter()
            .rev()
            .map(|v| if *sol.get(v).unwrap_or(&false) { '1' } else { '0' })
            .collect();
        let val = u32::from_str_radix(&bits, 2).unwrap();
        let lhs_val = ((val << 1) & ((1u32 << n) - 1)) >> 1;
        println!("  SAT! Контрпример: x = {}_2 ({})", bits, val);
        println!(
            "  (x << 1) >> 1 = {:0width$b}_2 ({}), x = {:0width$b}_2 ({})",
            lhs_val,
            lhs_val,
            val,
            val,
            width = n
        );
    } else {
        println!("  UNSAT");
    }

    // 2. Второй митер: (x << 1) >> 1 vs x & ((1 << (n-1)) - 1)
    let (_x2, nv2, cl2) = build_miter_cnf(n, true);
    fs::write("miter2_n4.cnf", to_dimacs(nv2, &cl2)).expect("не удалось записать miter2_n4.cnf");
    println!(
        "\nМитер 2 ((x << 1) >> 1 vs x & mask) при n={}: {} переменных, {} дизъюнктов",
        n,
        nv2,
        cl2.len()
    );
    if dpll(cl2, BTreeMap::new()).is_none() {
        println!("  UNSAT (исправленная оптимизация корректна!)");
    } else {
        println!("  SAT (найден контрпример!)");
    }
}