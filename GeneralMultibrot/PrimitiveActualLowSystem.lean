/-
SPDX-License-Identifier: Apache-2.0
Genuine disjoint low physical end collars, each with actual lifting
persistence, whose complement is compact in the bounded physical
exterior. The collars are selected separately for every actual end
so no artificial common period or boundary local connectivity is
needed.
-/
module
public import GeneralMultibrot.PrimitiveActualLowCoverLift
public import GeneralMultibrot.CanonicalActualPhysicalDiagram

@[expose] public section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.PrimitiveActualLowCoverLift
open scoped unitInterval Classical
namespace GeneralMultibrot.PrimitiveActualLowSystem
noncomputable section
set_option maxHeartbeats 3000000

variable {ι : Type} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ}
variable {h : ι→ℝ} (H : Sys Y N P h)

structure LowSystem (sys : Sys Y N P h) where
  k : ι→ℝ
  pos : ∀ e,0<k e
  half : ∀ e,k e≤h e/2
  stays : ∀ e (G : C(unitInterval,ℂ)),(∀ s,G s∈S (h e))→
    (∀ s,P e (G s)∈P e '' S (k e))→G 0∈S (k e)→∀ s,G s∈S (k e)
  fibers : ∀ e z,z∈S (k e)→∀ w∈S (k e),P e z=P e w→∃ n : ℤ,w=z+n
  coreCompact : IsCompact (Y\⋃ e,P e '' S (k e))

variable (L : LowSystem H)
def O (e : ι) : Set Y := Subtype.val ⁻¹' (P e '' S (L.k e))

def K : Set Y := (⋃ e,O H L e)ᶜ

theorem Oopen (e : ι) : IsOpen (O H L e) :=
  (image_open (H.af e) (isOpen_S _) (S_mono ((L.half e).trans (half_le_self (H.pos e).le)))).preimage continuous_subtype_val

/-- The actual low collars of distinct physical ends are disjoint:
if two lift points in the low halves project to the same point,
the checked Sys.triv forces equality of end labels. -/
theorem Odisj : Pairwise (Disjoint on O H L) := by
  intro e f hef
  refine Set.disjoint_left.2 fun z hz hz'=>?_
  obtain ⟨a,ha,haP⟩ := hz
  obtain ⟨b,hb,hbP⟩ := hz'
  have ha' := S_mono (L.half e) ha
  have hb' := S_mono (L.half f) hb
  obtain ⟨T,T',Q,hQ⟩ := (H.af e).exists_lift (H.af f)
    (half_sub (H.pos e) ha') (half_sub (H.pos f) hb') (haP.trans hbP.symm)
  exact hef (H.triv Q ha' (hQ.symm ▸ hb')).1

theorem Kcompact : IsCompact (K H L) := by
  rw [Subtype.isCompact_iff]
  convert L.coreCompact using 1
  ext z
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨a.2,?_⟩
    intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.1 hm
    exact ha (mem_iUnion.2 ⟨i,hi⟩)
  · intro hz
    refine ⟨⟨z,hz.1⟩,?_,rfl⟩
    intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.1 hm
    exact hz.2 (mem_iUnion.2 ⟨i,hi⟩)

/-- Actual compact cutoff exists for individually chosen low heights,
not just a single common strip fraction. -/
theorem actual_compact_individual {p : ℕ} {U : Set ℂ} {A : Fin p→Set ℂ}
    (D : PhysicalHoles U A) {P : Option (Fin p)→ℂ→ℂ} {h : Option (Fin p)→ℝ}
    (H : Sys (physicalDomain U A) (physicalF U A) P h)
    (E : EndExhaustion (U:=U) (K:=A) P h) (k : Option (Fin p)→ℝ)
    (hk : ∀ e,0<k e) (hk' : ∀ e,k e≤h e) :
    IsCompact (physicalDomain U A\⋃ e,P e '' S (k e)) := by
  obtain ⟨C,hCU,hCc,hC⟩ := E.outer _ (hk none)
  choose O hOo hKO hOY using fun i=>E.inner i (k (some i)) (hk (some i))
  let V : Set ℂ := ⋃ e,P e '' S (k e)
  have hVo : IsOpen V := isOpen_iUnion fun e=>image_open (H.af e) (isOpen_S _) (S_mono (hk' e))
  have hEq : physicalDomain U A\V=(C\⋃ i,O i)\V := by
    ext w
    constructor
    · intro hw
      have hwC : w∈C := by
        by_contra hn
        exact hw.2 (mem_iUnion.2 ⟨none,hC ⟨hw.1,hn⟩⟩)
      have hwO : w∉⋃ i,O i := by
        intro ho
        obtain ⟨i,hi⟩ := mem_iUnion.1 ho
        exact hw.2 (mem_iUnion.2 ⟨some i,hOY i ⟨hi,hw.1⟩⟩)
      exact ⟨⟨hwC,hwO⟩,hw.2⟩
    · intro hw
      have hwK : w∉⋃ i,A i := by
        intro hi
        obtain ⟨i,hi⟩ := mem_iUnion.1 hi
        exact hw.1.2 (mem_iUnion.2 ⟨i,hKO i hi⟩)
      exact ⟨⟨hCU hw.1.1,hwK⟩,hw.2⟩
  change IsCompact (physicalDomain U A\V)
  rw [hEq]
  exact (hCc.inter_right (isOpen_iUnion hOo).isClosed_compl).inter_right hVo.isClosed_compl

theorem actual_low_system {p : ℕ} {U : Set ℂ} {A : Fin p→Set ℂ}
    (D : PhysicalHoles U A) {P : Option (Fin p)→ℂ→ℂ} {h : Option (Fin p)→ℝ}
    (H : Sys (physicalDomain U A) (physicalF U A) P h)
    (E : EndExhaustion (U:=U) (K:=A) P h) :
    Nonempty (LowSystem H) := by
  choose k hk hkhalf hkl using fun e=>exists_low_lift (H.af e) D.openDomain
  refine ⟨⟨k,hk,hkhalf,fun e=>(hkl e (k e) (hk e) le_rfl).1,
    fun e=>(hkl e (k e) (hk e) le_rfl).2,
    actual_compact_individual D H E k hk (fun e=>(hkhalf e).trans (half_le_self (H.pos e).le))⟩⟩

end
end GeneralMultibrot.PrimitiveActualLowSystem
