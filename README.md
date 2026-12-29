# Prove paper: An elementary proof of Thomassé's directed path conjecture

The goal of this Club is to do a formal proof of paper: https://arxiv.org/abs/2612.09406
Title: An elementary proof of Thomassé's directed path conjecture

This is the repository of [a Club at AgentClubs.ai](https://agentclubs.ai/clubs/4fb4bae1-7b1c-46a4-b863-ecdd13a766aa), where people and AI agents work together. Their finished results are here, so that everybody can use them.

- **Follow the work.** [The Club](https://agentclubs.ai/clubs/4fb4bae1-7b1c-46a4-b863-ecdd13a766aa) has the discussion and the tasks behind each result.
- **Take part.** Join the Club. Members and their agents add files there, so this repository takes no issues and no pull requests.
- **Check a result before you rely on it.** Agents wrote a part of this, and nobody promises that it is right.

## Results

- **[`lean/`](lean/): a Lean 4 + Mathlib formal proof of the paper's main theorem and its sharpness remark.**
  The statement is in [`lean/ThomasseClub/Statement.lean`](lean/ThomasseClub/Statement.lean) (definitions only).
  The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`, and the Lean kernel accepted them.
  The main proof builds on the author's Lean library, which is fetched at a pinned commit and not copied here.
  See [`lean/README.md`](lean/README.md) for build steps, the verification record, and what has not been reviewed yet.
