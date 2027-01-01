/-
SPDX-License-Identifier: Apache-2.0
Physical finite disk complete-block structure, from Kaarel Kurik
(Amplification.lean and KahnTreeBase.lean, pinned 1927e00d).
-/
module
public import GeneralMultibrot.PrimitiveFiniteDiskGraph

@[expose] public section
open Set Filter Topology Metric
namespace GeneralMultibrot.PrimitiveFiniteRegulatedHull
noncomputable section
set_option maxHeartbeats 5000000
open GeneralMultibrot.PrimitiveRegulatedCore
structure Blocks {V : Type*} (G : SimpleGraph V) where
  B : Type*
  verts : B → Set V
  complete : ∀ Q, ∀ u ∈ verts Q, ∀ v ∈ verts Q, u ≠ v → G.Adj u v
  cover : ∀ {u v}, G.Adj u v → ∃ Q, u ∈ verts Q ∧ v ∈ verts Q
  edge_unique : ∀ {u v Q Q'}, u ≠ v → u ∈ verts Q → v ∈ verts Q → u ∈ verts Q' → v ∈ verts Q' →
    Q = Q'
  /-- distinct blocks at `v` lie in different components of `G \ v` -/
  sep : ∀ {v u u' Q Q'}, v ∈ verts Q → v ∈ verts Q' → u ∈ verts Q → u' ∈ verts Q' → u ≠ v →
    u' ≠ v → (∃ w : G.Walk u u', v ∉ w.support) → Q = Q'


namespace Dk
variable {K : Set ℂ} {φ : Set ℂ→ℂ→ℂ} {o : ℂ} {Y E : Set ℂ}
variable (B : Dk K φ o Y E)
local notation "cp" => connectedComponentIn E
variable {V : Type} {G : SimpleGraph V} {j : Set ℂ → V} (hj : Function.Injective j)
  (hG : ∀ u v, G.Adj u v ↔ ∃ x y, Ed K φ o Y E x y ∧ u = j (connectedComponentIn E x) ∧ v = j (connectedComponentIn E y))
include B hj hG
def blocks : GeneralMultibrot.PrimitiveFiniteRegulatedHull.Blocks.{0, 0} G where
  B := {X : Set ℂ // IsX K φ o Y E X}
  verts X := {v | ∃ q ∈ closure X.1 ∩ E, v = j (cp q)}
  complete := by
    rintro ⟨X, hX⟩ _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact (hG _ _).2 ⟨q, q', B.ed hX hq.1 hq'.1 hq.2 hq'.2 fun h => hne (by rw [h]), rfl, rfl⟩
  cover := by
    intro u v h
    obtain ⟨x, y, h1, rfl, rfl⟩ := (hG _ _).1 h
    obtain ⟨X, hX, h2, h3⟩ := B.ofEd h1
    exact ⟨⟨X, hX⟩, ⟨x, ⟨h2, h1.xE⟩, rfl⟩, ⟨y, ⟨h3, h1.yE⟩, rfl⟩⟩
  edge_unique := by
    rintro u v ⟨X, hX⟩ ⟨X', hX'⟩ hne ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩ ⟨q', hq', e1⟩ ⟨r', hr', e2⟩
    refine Subtype.ext (B.sep hj hG hX hX' hq hr hq' hr' (hj e2) (SimpleGraph.Walk.nil.copy rfl e1) ?_)
    simpa using hne.symm
  sep := by
    rintro v u u' ⟨X, hX⟩ ⟨X', hX'⟩ ⟨r, hr, rfl⟩ ⟨r', hr', e⟩ ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩ - - ⟨W, hW⟩
    exact Subtype.ext (B.sep hj hG hX hX' hq hr hq' hr' (hj e) W hW)


end Dk
end
end GeneralMultibrot.PrimitiveFiniteRegulatedHull
