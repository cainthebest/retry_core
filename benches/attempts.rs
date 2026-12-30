use retry_core::Retry;
use std::future::{Future, ready};
use std::hint::black_box;
use std::pin::pin;
use std::task::{Context, Poll, Waker};
use std::time::Instant;

const ATTEMPTS: usize = 8;
const RUNS: usize = 100_000;
type Outcome = Result<usize, [usize; ATTEMPTS]>;

fn operation(succeed_on: usize) -> impl FnMut() -> Result<usize, usize> {
    let mut calls = 0;
    move || {
        calls += 1;
        if black_box(calls) == succeed_on {
            Ok(calls)
        } else {
            Err(calls)
        }
    }
}

fn blocking(succeed_on: usize) -> Outcome {
    operation(succeed_on).retry::<ATTEMPTS>()
}

fn immediately_ready(succeed_on: usize) -> Outcome {
    let mut call = operation(succeed_on);
    let mut retry = pin!((|| ready(call())).retry::<ATTEMPTS>());
    // All operations are ready and this small retry budget fits in a single poll.
    match retry.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
        Poll::Ready(result) => result,
        Poll::Pending => panic!("unexpected suspension in the ready benchmark"),
    }
}

fn measure(mode: &str, run: impl Fn(usize) -> Outcome) {
    for (case, succeed_on, expected) in [
        ("first", 1, Ok(1)),
        ("fourth", 4, Ok(4)),
        ("exhausted", 0, Err([1, 2, 3, 4, 5, 6, 7, 8])),
    ] {
        // Check the outcome and attempted work outside the timed section.
        assert_eq!(run(succeed_on), expected);
        let attempts = expected.unwrap_or(ATTEMPTS);
        let mut samples = [0; 11];
        for sample in &mut samples {
            let start = Instant::now();
            for _ in 0..RUNS {
                let _ = black_box(run(black_box(succeed_on)));
            }
            *sample = start.elapsed().as_nanos();
        }
        samples.sort_unstable();
        let per_call = samples[samples.len() / 2] as f64 / RUNS as f64;
        let per_attempt = per_call / attempts as f64;
        println!("{mode:8} {case:10} {per_call:8.2} ns/call {per_attempt:8.2} ns/attempt");
    }
}

fn main() {
    measure("blocking", blocking);
    measure("ready", immediately_ready);
}
