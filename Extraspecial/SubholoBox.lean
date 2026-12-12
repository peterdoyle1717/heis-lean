import Extraspecial.SubholoDefs

/-!
# Extraspecial.SubholoBox — subholomorphy from a box step law (Phase 1, packet 2)

The rank-k port of `Census.subholoBlack_of_box_step` (`Census/Subholo.lean:310`):
a **box step law** — every rooted automorphism re-labels its right-steps by a
single `σ : Step k → Step k` — packages into a group automorphism preserving the
black generating set `S`, hence subholomorphy. The packaging is pure word
algebra (`word_transport` + multiplicativity), with two clearly separated
inputs:

* `hsurj` — **word-surjectivity** `∀ q, ∃ w, q = evalWord w`, the connectivity
  fact. It is a pure (no `5 ≤ n`) lemma about the principal quotient, proved
  separately (packet 2b: plane word hitting `projT q` via
  `projT_evalWord_replicate`, then the central fibre via `redReach_iff_same_proj`
  and `evalWord_comm0`); threaded as a hypothesis here so the reduction lands
  independently of that bookkeeping.
* `hbox` — the **box step law**, supplied later from the torus reconstruction
  (the arbitrary-base step law, packets 3–4 — Codex's flagged main gap).

So this reduces the whole rank-k subholomorphy headline to those two inputs.
-/

namespace Extraspecial

/-- **Subholomorphy from a box step law.** If every element of `X k n` is a word
(`hsurj`), and every rooted `BlackAut` re-labels its right-steps by a fixed
`σ : Step k → Step k` (`hbox`), then the black graph is subholomorphic: the box
law transports along words (`word_transport`) to give multiplicativity, and `σ`
witnesses `maps_S`, so `φ` *is* a group automorphism preserving `S`. -/
theorem subholoBlack_of_box_step (k n : Nat) [NeZero n]
    (hsurj : ∀ q : X k n, ∃ w : Word k, q = evalWord k n w)
    (hbox : ∀ φ : BlackAut k n, IsRooted φ →
      ∃ σ : Step k → Step k, ∀ (p : X k n) (s : Step k),
        φ.toFun (p * evalStep s) = φ.toFun p * evalStep (σ s)) :
    subholoBlack k n := by
  intro φ hroot
  have hroot' : φ.toFun 1 = 1 := hroot
  obtain ⟨σ, hstep⟩ := hbox φ hroot
  have hword := word_transport k n φ σ hstep
  have hmul : ∀ p q : X k n, φ.toFun (p * q) = φ.toFun p * φ.toFun q := by
    intro p q
    obtain ⟨v, rfl⟩ := hsurj q
    have heval := hword v 1
    rw [one_mul_X, hroot', one_mul_X] at heval
    rw [hword v p, heval]
  exact ⟨⟨φ.toFun, φ.invFun, φ.left_inv, φ.right_inv, hmul,
      fun s => ⟨σ s, by have h := hstep 1 s; rwa [one_mul_X, hroot', one_mul_X] at h⟩⟩,
    fun _ => rfl⟩

end Extraspecial
