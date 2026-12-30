> [!IMPORTANT]
> `retry_core` is currently in beta and under active development.
> APIs may change before the stable `v1.0.0` release.
> Production use is not recommended yet.

<h1 align="center">Retry Core</h1>

<p align="center">
  A library for retrying fallible blocking and asynchronous operations.
</p>

<p align="center">
  <a href="https://crates.io/crates/retry_core"><img src="https://img.shields.io/crates/v/retry_core?style=for-the-badge&logo=rust&logoColor=white&label=crates.io&color=CE412B" alt="Crates.io"></a>
  <a href="https://github.com/cainthebest/retry_core"><img src="https://img.shields.io/badge/source-GitHub-181717?style=for-the-badge&logo=github&logoColor=white" alt="GitHub"></a>
  <a href="https://github.com/cainthebest/retry_core/issues"><img src="https://img.shields.io/github/issues/cainthebest/retry_core?style=for-the-badge&logo=github&logoColor=white&label=issues&labelColor=1b1b1b&color=D97706" alt="Issues"></a>
  <a href="https://github.com/cainthebest/retry_core/blob/main/LICENSE"><img src="https://img.shields.io/badge/license-MIT-22C55E?style=for-the-badge" alt="MIT License"></a>
</p>

---

## Installation

Add `retry_core` from [crates.io](https://crates.io/crates/retry_core) using Cargo:

```bash
cargo add retry_core
```

For prerelease versions, specify the version explicitly if required:

```bash
cargo add retry_core@1.0.0-beta.1
```

## Benchmarks

Run `cargo bench --bench attempts` to compare blocking calls with immediately
ready futures. Each mode succeeds on the first or fourth attempt, or exhausts
all eight attempts. The benchmark checks the outcomes before timing and reports
the median of 11 batches of 100,000 calls, both per call and per attempt.

Compare runs on the same machine and toolchain. The numbers include the small
test operation and, for futures, polling, but no executor, I/O, or retry delay.
The benchmark uses the standard library; the crate remains `no_std`.

## Issues

Bug reports, feature requests, and other feedback can be submitted through the [GitHub issue tracker](https://github.com/cainthebest/retry_core/issues).

When reporting a bug, include enough information to reproduce the problem where possible.

## Contributing

Contributions are welcome.

Before making a larger change, consider opening an issue first so the proposed change can be discussed.

Pull requests should remain focused and avoid unrelated changes.

## License

`retry_core` is distributed under the [MIT License](https://github.com/cainthebest/retry_core/blob/main/LICENSE).
