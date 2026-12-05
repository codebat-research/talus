//! Run a binary's main logic on a thread with a large, explicit stack.
//!
//! The demo binaries keep large ML-DSA-65/87 values on the stack. In debug builds (no inlining
//! or frame merging) this exceeds the 1 MiB default main-thread stack on Windows, and the
//! process aborts with "thread 'main' has overflowed its stack". Release builds and Linux's
//! 8 MiB default are not affected, but the explicit stack makes the binaries independent of
//! the platform default.

use std::future::Future;

/// Stack size for the main thread and the tokio worker threads of the demo binaries.
pub const MAIN_STACK_BYTES: usize = 32 << 20;

/// Runs `f` on a thread with [`MAIN_STACK_BYTES`] of stack and returns its result. A panic in
/// `f` is propagated unchanged.
pub fn run<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    let handle = std::thread::Builder::new()
        .name("main".into())
        .stack_size(MAIN_STACK_BYTES)
        .spawn(f)
        .expect("spawn the main thread");
    match handle.join() {
        Ok(v) => v,
        Err(panic) => std::panic::resume_unwind(panic),
    }
}

/// Runs the future made by `f` on a multi-threaded tokio runtime whose `block_on` thread and
/// worker threads all have [`MAIN_STACK_BYTES`] of stack.
pub fn run_tokio<T, Fut>(f: impl FnOnce() -> Fut + Send + 'static) -> anyhow::Result<T>
where
    T: Send + 'static,
    Fut: Future<Output = anyhow::Result<T>>,
{
    run(move || {
        let rt = tokio::runtime::Builder::new_multi_thread()
            .enable_all()
            .thread_stack_size(MAIN_STACK_BYTES)
            .build()?;
        rt.block_on(f())
    })
}
