# Security

## Status

Only the latest release receives fixes.

## Reporting a problem

Please report a suspected weakness privately first, through the private vulnerability reporting feature of the repository's host. We'd like to hear about anything that contradicts what [docs/claims.md](docs/claims.md) says is proved or tested, in particular:

- An error in a Lean statement, a definition that does not match the specification or a theorem that says less than the claims page states.
- An attack that costs less than the estimates in [docs/parameters.md](docs/parameters.md).
- A difference between the Rust code and the specification.
- A timing leak in the Rust code, on any compiler, optimisation level or machine.

Please include the commit you looked at, what you expected and what happened, and a way to reproduce it if there is one. We acknowledge reports within 14 days, and we credit reporters in the published advisory unless they ask us not to.

Use the repository's public issue tracker to report mistakes in the documents and anything else that does not affect security.

## What is out of scope

The [README](README.md) and the claims page list what is not covered: power, electromagnetic and fault attacks, multi-user security, concrete security levels read off the proofs and the timing of key generation's sampler. The proof reductions are loose, and the sampler's timing depends on its number of rejections, as HQC's does. Reports on these are still welcome, but they do not contradict a claim.
