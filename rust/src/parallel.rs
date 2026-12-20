//! Pure parallel operations on independent inputs.
//!
//! A call enters the pool once. Forks stay inside it so each tree and
//! each layer can reuse the same workers. A single worker or a failed
//! pool initialization selects the sequential path.
use rayon::prelude::*;
use std::sync::OnceLock;

static WORKERS: OnceLock<Option<rayon::ThreadPool>> = OnceLock::new();

fn pool() -> Option<&'static rayon::ThreadPool> {
    WORKERS
        .get_or_init(|| {
            let available = std::thread::available_parallelism().map_or(1, usize::from);
            let workers = std::env::var("RAYON_NUM_THREADS")
                .ok()
                .and_then(|x| x.parse().ok())
                .filter(|&n| n > 0)
                .unwrap_or(available.min(8));
            if workers == 1 {
                return None;
            }
            rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .build()
                .ok()
        })
        .as_ref()
}

pub(crate) fn run<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    match pool() {
        Some(pool) => pool.install(f),
        None => f(),
    }
}

pub(crate) fn pair<const N: usize>(
    l: impl FnOnce() -> [u8; N] + Send,
    r: impl FnOnce() -> [u8; N] + Send,
) -> ([u8; N], [u8; N]) {
    if pool().is_some() {
        rayon::join(l, r)
    } else {
        (l(), r())
    }
}

pub(crate) fn map<const N: usize, const L: usize, F: Fn(usize) -> [u8; N] + Sync>(
    f: F,
) -> [[u8; N]; L] {
    if pool().is_none() {
        return std::array::from_fn(f);
    }
    // Each authentication subtree can occupy its own worker. Group
    // several short chains into a task to amortize scheduling overhead.
    let grain = if L < 10 {
        1
    } else if N == 16 {
        3
    } else {
        2
    };
    let mut nodes = [[0; N]; L];
    nodes
        .par_iter_mut()
        .enumerate()
        .with_min_len(grain)
        .for_each(|(i, n)| *n = f(i));
    nodes
}

/// Batch independent SHAKE operations when all work runs on one thread.
pub(crate) fn sequential() -> bool {
    pool().is_none()
}
