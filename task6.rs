//! Задача 6.4: Проверяющая программа (верификатор) для резолюционных выводов.
//!
//! Без внешних зависимостей. Запуск:
//!   rustc -O task6_resolution_checker.rs -o task6_resolution_checker && ./task6_resolution_checker

use std::collections::BTreeSet;

type Clause = BTreeSet<String>;

fn normalize_lit(lit: &str) -> String {
    let s = lit.trim();
    if let Some(rest) = s
        .strip_prefix('¬')
        .or_else(|| s.strip_prefix('~'))
        .or_else(|| s.strip_prefix('-'))
    {
        format!("¬{}", rest.trim())
    } else {
        s.to_string()
    }
}

fn negate_lit(lit: &str) -> String {
    let n = normalize_lit(lit);
    if let Some(rest) = n.strip_prefix('¬') {
        rest.to_string()
    } else {
        format!("¬{}", n)
    }
}

fn var_name(lit: &str) -> &str {
    lit.strip_prefix('¬').unwrap_or(lit)
}

fn make_clause(lits: &[&str]) -> Clause {
    lits.iter()
        .map(|s| normalize_lit(s))
        .filter(|s| !s.is_empty())
        .collect()
}

fn fmt_clause(cl: &Clause) -> String {
    if cl.is_empty() {
        return "□ (пустой дизъюнкт)".to_string();
    }
    let mut items: Vec<&String> = cl.iter().collect();
    items.sort_by_key(|s| (var_name(s), s.starts_with('¬')));
    let joined: Vec<&str> = items.iter().map(|s| s.as_str()).collect();
    format!("({})", joined.join(" ∨ "))
}

fn check_resolution_step(p1: &Clause, p2: &Clause, claimed: &Clause) -> (bool, String) {
    let comp_lits: Vec<String> = p1
        .iter()
        .filter(|l| p2.contains(&negate_lit(l)))
        .cloned()
        .collect();
    if comp_lits.is_empty() {
        return (
            false,
            "нет комплементарной пары литералов между родителями".to_string(),
        );
    }
    let mut possible = Vec::new();
    for l in &comp_lits {
        let neg = negate_lit(l);
        let mut expected: Clause = p1.iter().filter(|&x| x != l).cloned().collect();
        for x in p2 {
            if x != &neg {
                expected.insert(x.clone());
            }
        }
        if &expected == claimed {
            return (
                true,
                format!("OK (резолюция по переменной {})", var_name(l)),
            );
        }
        possible.push(fmt_clause(&expected));
    }
    (
        false,
        format!("неверная резольвента; возможные результаты: {}", possible.join(", ")),
    )
}

struct Step {
    p1: usize,
    p2: usize,
    resolvent: Clause,
}

fn verify_proof(cnf: &[Clause], steps: &[Step], title: &str) -> bool {
    println!("=== {} ===", title);
    let mut clauses: Vec<Clause> = cnf.to_vec();
    for (i, c) in cnf.iter().enumerate() {
        println!("  [{}] (исходный) {}", i, fmt_clause(c));
    }

    let mut all_ok = true;
    for (offset, st) in steps.iter().enumerate() {
        let step_no = cnf.len() + offset;
        if st.p1 >= clauses.len() || st.p2 >= clauses.len() {
            println!(
                "  [{}] НЕВЕРНО: индекс родителя вне диапазона ({}, {})",
                step_no, st.p1, st.p2
            );
            all_ok = false;
            clauses.push(st.resolvent.clone());
            continue;
        }
        let (ok, msg) = check_resolution_step(&clauses[st.p1], &clauses[st.p2], &st.resolvent);
        let status = if ok { "ВЕРНО" } else { "НЕВЕРНО" };
        println!(
            "  [{}] из [{}] и [{}] -> {} : {} — {}",
            step_no,
            st.p1,
            st.p2,
            fmt_clause(&st.resolvent),
            status,
            msg
        );
        if !ok {
            all_ok = false;
        }
        clauses.push(st.resolvent.clone());
    }

    let Some(last) = steps.last() else {
        println!("ИТОГ: НЕТ ШАГОВ ВЫВОДА.\n");
        return false;
    };
    let final_empty = last.resolvent.is_empty();
    if all_ok && final_empty {
        println!("ИТОГ: ДОКАЗАТЕЛЬСТВО КОРРЕКТНО (пустой дизъюнкт выведен).\n");
        true
    } else if !final_empty {
        println!("ИТОГ: ДОКАЗАТЕЛЬСТВО НЕ ЗАВЕРШЕНО (последний дизъюнкт не пуст).\n");
        false
    } else {
        println!("ИТОГ: ДОКАЗАТЕЛЬСТВО НЕКОРРЕКТНО (есть ошибочные шаги).\n");
        false
    }
}

fn main() {
    // КНФ из условия задачи 6: (A ∨ B) ∧ (¬A ∨ C) ∧ (¬B ∨ C) ∧ (¬C)
    let cnf = vec![
        make_clause(&["A", "B"]),  // [0]
        make_clause(&["¬A", "C"]), // [1]
        make_clause(&["¬B", "C"]), // [2]
        make_clause(&["¬C"]),      // [3]
    ];

    let valid_steps = vec![
        Step { p1: 1, p2: 3, resolvent: make_clause(&["¬A"]) },
        Step { p1: 2, p2: 3, resolvent: make_clause(&["¬B"]) },
        Step { p1: 0, p2: 4, resolvent: make_clause(&["B"]) },
        Step { p1: 6, p2: 5, resolvent: make_clause(&[]) },
    ];
    verify_proof(&cnf, &valid_steps, "Проверка 1: корректный вывод для КНФ из условия");

    // Заведомо неверный шаг: из [0] (A ∨ B) и [1] (¬A ∨ C) пытаемся вывести (B ∨ ¬C)
    let invalid_steps = vec![
        Step { p1: 0, p2: 1, resolvent: make_clause(&["B", "¬C"]) },
        Step { p1: 4, p2: 3, resolvent: make_clause(&["B"]) },
        Step { p1: 5, p2: 2, resolvent: make_clause(&["C"]) },
        Step { p1: 6, p2: 3, resolvent: make_clause(&[]) },
    ];
    verify_proof(&cnf, &invalid_steps, "Проверка 2: вывод с заведомо неверным шагом");
}