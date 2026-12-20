//! Задача 5: Сканер периметра (Minesweeper -> КНФ / DIMACS -> встроенный DPLL SAT-решатель).
//!
//! Без внешних зависимостей. Запуск:
//!   rustc -O task5_minesweeper_sat.rs -o task5_minesweeper_sat && ./task5_minesweeper_sat

use std::collections::{BTreeMap, BTreeSet};
use std::fs;

type Clause = Vec<i32>;
type Cnf = Vec<Clause>;

const COLS: [&str; 4] = ["а", "б", "в", "г"];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Cell {
    Hidden,
    Clue(u8),
}

fn board_original() -> [[Cell; 4]; 4] {
    use Cell::*;
    [
        [Hidden, Hidden, Hidden, Hidden],
        [Hidden, Clue(3), Clue(1), Clue(1)],
        [Hidden, Clue(1), Clue(0), Clue(0)],
        [Hidden, Clue(1), Clue(0), Clue(0)],
    ]
}

fn board_modified() -> [[Cell; 4]; 4] {
    use Cell::*;
    [
        [Hidden, Hidden, Hidden, Hidden],
        [Hidden, Clue(3), Clue(1), Clue(1)],
        [Hidden, Clue(0), Clue(0), Clue(0)],
        [Hidden, Clue(1), Clue(0), Clue(0)],
    ]
}

fn var_id(r: usize, c: usize, width: usize) -> i32 {
    (r * width + c + 1) as i32
}

fn neighbors(r: usize, c: usize, height: usize, width: usize) -> Vec<(usize, usize)> {
    let mut res = Vec::new();
    for dr in -1isize..=1 {
        for dc in -1isize..=1 {
            if dr == 0 && dc == 0 {
                continue;
            }
            let nr = r as isize + dr;
            let nc = c as isize + dc;
            if nr >= 0 && nr < height as isize && nc >= 0 && nc < width as isize {
                res.push((nr as usize, nc as usize));
            }
        }
    }
    res
}

fn combinations_rec(items: &[i32], k: usize, start: usize, cur: &mut Vec<i32>, out: &mut Vec<Vec<i32>>) {
    if cur.len() == k {
        out.push(cur.clone());
        return;
    }
    if start + (k - cur.len()) > items.len() {
        return;
    }
    for i in start..items.len() {
        cur.push(items[i]);
        combinations_rec(items, k, i + 1, cur, out);
        cur.pop();
    }
}

fn combinations(items: &[i32], k: usize) -> Vec<Vec<i32>> {
    let mut out = Vec::new();
    let mut cur = Vec::new();
    combinations_rec(items, k, 0, &mut cur, &mut out);
    out
}

fn exactly_k_clauses(vars: &[i32], k: usize) -> Cnf {
    let m = vars.len();
    let mut clauses = Cnf::new();
    if k > m {
        clauses.push(vec![]);
        return clauses;
    }
    if k == 0 {
        for &v in vars {
            clauses.push(vec![-v]);
        }
        return clauses;
    }
    if k == m {
        for &v in vars {
            clauses.push(vec![v]);
        }
        return clauses;
    }
    // Не менее k: в любом подмножестве размера m - k + 1 хотя бы одна истинна
    for comb in combinations(vars, m - k + 1) {
        clauses.push(comb);
    }
    // Не более k: в любом подмножестве размера k + 1 хотя бы одна ложна
    for comb in combinations(vars, k + 1) {
        clauses.push(comb.into_iter().map(|v| -v).collect());
    }
    clauses
}

fn encode_board(board: &[[Cell; 4]; 4], active_clues: Option<&BTreeSet<(usize, usize)>>) -> (usize, Cnf) {
    let h = 4;
    let w = 4;
    let mut clauses = Cnf::new();
    for r in 0..h {
        for c in 0..w {
            if let Cell::Clue(k) = board[r][c] {
                // На открытой клетке мины быть не может
                clauses.push(vec![-var_id(r, c, w)]);
                let include = match active_clues {
                    None => true,
                    Some(set) => set.contains(&(r, c)),
                };
                if include {
                    let nbr_vars: Vec<i32> = neighbors(r, c, h, w)
                        .into_iter()
                        .map(|(nr, nc)| var_id(nr, nc, w))
                        .collect();
                    clauses.extend(exactly_k_clauses(&nbr_vars, k as usize));
                }
            }
        }
    }
    (h * w, clauses)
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
    let mut new_clauses = Vec::with_capacity(clauses.len());
    for cl in clauses {
        if cl.contains(&lit) {
            continue;
        }
        if cl.contains(&(-lit)) {
            let reduced: Clause = cl.iter().copied().filter(|&x| x != -lit).collect();
            if reduced.is_empty() {
                return None;
            }
            new_clauses.push(reduced);
        } else {
            new_clauses.push(cl.clone());
        }
    }
    Some(new_clauses)
}

fn unit_propagate(mut clauses: Cnf, mut assign: BTreeMap<i32, bool>) -> Option<(Cnf, BTreeMap<i32, bool>)> {
    loop {
        let unit = clauses.iter().find(|cl| cl.len() == 1).map(|cl| cl[0]);
        let Some(lit) = unit else {
            return Some((clauses, assign));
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
}

fn dpll_all(
    clauses: Cnf,
    assign: BTreeMap<i32, bool>,
    num_vars: usize,
    limit: usize,
    solutions: &mut Vec<BTreeMap<i32, bool>>,
) {
    if solutions.len() >= limit {
        return;
    }
    let Some((cls, asg)) = unit_propagate(clauses, assign) else {
        return;
    };
    if cls.is_empty() {
        let mut full = BTreeMap::new();
        for v in 1..=(num_vars as i32) {
            full.insert(v, *asg.get(&v).unwrap_or(&false));
        }
        if !solutions.contains(&full) {
            solutions.push(full);
        }
        return;
    }
    let shortest = cls.iter().min_by_key(|c| c.len()).unwrap();
    let var = shortest[0].abs();
    for val in [true, false] {
        let lit = if val { var } else { -var };
        if let Some(sub) = simplify(&cls, lit) {
            let mut next_asg = asg.clone();
            next_asg.insert(var, val);
            dpll_all(sub, next_asg, num_vars, limit, solutions);
        }
    }
}

fn is_sat(clauses: &Cnf, num_vars: usize) -> bool {
    let mut sols = Vec::new();
    dpll_all(clauses.clone(), BTreeMap::new(), num_vars, 1, &mut sols);
    !sols.is_empty()
}

fn verify_solution(board: &[[Cell; 4]; 4], sol: &BTreeMap<i32, bool>) -> bool {
    for r in 0..4 {
        for c in 0..4 {
            if let Cell::Clue(k) = board[r][c] {
                if *sol.get(&var_id(r, c, 4)).unwrap_or(&false) {
                    return false;
                }
                let cnt = neighbors(r, c, 4, 4)
                    .into_iter()
                    .filter(|&(nr, nc)| *sol.get(&var_id(nr, nc, 4)).unwrap_or(&false))
                    .count();
                if cnt != k as usize {
                    return false;
                }
            }
        }
    }
    true
}

fn subset_indices(n: usize, k: usize, start: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
    if cur.len() == k {
        out.push(cur.clone());
        return;
    }
    if start + (k - cur.len()) > n {
        return;
    }
    for i in start..n {
        cur.push(i);
        subset_indices(n, k, i + 1, cur, out);
        cur.pop();
    }
}

fn find_all_muses(board: &[[Cell; 4]; 4]) -> Vec<BTreeSet<(usize, usize)>> {
    let mut clues = Vec::new();
    for r in 0..4 {
        for c in 0..4 {
            if matches!(board[r][c], Cell::Clue(_)) {
                clues.push((r, c));
            }
        }
    }
    let mut muses: Vec<BTreeSet<(usize, usize)>> = Vec::new();
    for size in 1..=clues.len() {
        let mut idxs_list = Vec::new();
        let mut cur = Vec::new();
        subset_indices(clues.len(), size, 0, &mut cur, &mut idxs_list);
        for idxs in idxs_list {
            let s: BTreeSet<(usize, usize)> = idxs.into_iter().map(|i| clues[i]).collect();
            if muses.iter().any(|m| m.is_subset(&s)) {
                continue;
            }
            let (nv, cls) = encode_board(board, Some(&s));
            if !is_sat(&cls, nv) {
                muses.push(s);
            }
        }
    }
    muses
}

fn main() {
    let board = board_original();
    let (num_vars, clauses) = encode_board(&board, None);
    let dimacs = to_dimacs(num_vars, &clauses);
    fs::write("minesweeper_4x4.cnf", dimacs).expect("не удалось записать minesweeper_4x4.cnf");
    println!(
        "DIMACS записан в minesweeper_4x4.cnf ({} переменных, {} дизъюнктов).",
        num_vars,
        clauses.len()
    );

    let mut sols = Vec::new();
    dpll_all(clauses, BTreeMap::new(), num_vars, 10, &mut sols);
    println!("Найдено решений: {}", sols.len());
    for (idx, sol) in sols.iter().enumerate() {
        let ok = verify_solution(&board, sol);
        println!("Решение #{} (проверка={}):", idx + 1, ok);
        let mut mines = Vec::new();
        for r in 0..4 {
            let mut row = Vec::new();
            for c in 0..4 {
                let v = var_id(r, c, 4);
                if *sol.get(&v).unwrap_or(&false) {
                    row.push("*".to_string());
                    mines.push(format!("({}, {})", r + 1, COLS[c]));
                } else if let Cell::Clue(k) = board[r][c] {
                    row.push(k.to_string());
                } else {
                    row.push(".".to_string());
                }
            }
            println!("{}", row.join(" "));
        }
        println!("Мины: {}", mines.join(", "));
    }

    let mod_board = board_modified();
    let (nv_m, cls_m) = encode_board(&mod_board, None);
    println!("\nИзменённое поле ((3, б): 1 -> 0): SAT = {}", is_sat(&cls_m, nv_m));
    let muses = find_all_muses(&mod_board);
    println!("Найдено минимальных невыполнимых подмножеств подсказок (MUS): {}", muses.len());
    for (i, mus) in muses.iter().enumerate() {
        let parts: Vec<String> = mus
            .iter()
            .map(|&(r, c)| match mod_board[r][c] {
                Cell::Clue(k) => format!("({},{})={}", r + 1, COLS[c], k),
                Cell::Hidden => unreachable!(),
            })
            .collect();
        println!("  MUS #{}: {{{}}}", i + 1, parts.join(", "));
    }
}