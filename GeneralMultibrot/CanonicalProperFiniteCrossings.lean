/-
Private general-degree Multibrot. Proper ideal class finite-crossing
representatives for AL 6.4: trim checked cut-free collars, replace the
actual compact middle in its physical fixed-end homotopy class, lift
the replacement back to precisely the same deck endpoints, then
splice both original proper tails. No boundary LC or endpoint landing
extension is assumed.
-/
module
public import GeneralMultibrot.CanonicalFiniteCutPaths
public import GeneralMultibrot.CanonicalProperAvoidanceSplice
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
open Set Filter Topology Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum

def stripCut {h : ℝ} {X : Type*} (p : S h→X) (C : Set X) : Set ℂ :=
  {z|∃ hz:z∈S h,p ⟨z,hz⟩∈C}

def ProperFiniteCutTimes {h e f : ℝ} {J K : Set ℝ} {X : Type*}
    (p : S h→X) (C : Set X) (γ : ProperIdealPath h e f J K) : Prop :=
  {t : I|t∈Ioo 0 1∧γ.path t∈stripCut p C}.Finite

/-- Exact fixed-deck replacement of a compact core between two
cut-free proper tails. Both original ideal coordinates are preserved,
and the whole proper ideal interval class has a genuine finite set of
parameter crossings. -/
theorem actual_proper_finite_crossing_class {h e f : ℝ} {J K : Set ℝ}
    {X : Type*} [TopologicalSpace X] {p : S h→X} (cov : IsCoveringMap p)
    {C : Set X} (hBox : ∀ x : X,∃ M : LocalCutChart C,x∈M.U)
    (hJ : Convex ℝ J) (hK : Convex ℝ K) (γ : ProperIdealPath h e f J K)
    {a b : I} (ha : 0<a) (hab : a≤b) (hb : b<1)
    (hLeft : ∀ t∈Ioc (0:I) a,γ.path t∉stripCut p C)
    (hRight : ∀ t∈Ico b (1:I),γ.path t∉stripCut p C) :
    ∃ β : ProperIdealPath h e f J K, β.path 0=γ.path 0 ∧ β.path 1=γ.path 1 ∧
      ProperFiniteCutTimes p C β ∧
      ∃ H : C(I×I,ℂ),(∀ t,H (0,t)=γ.path t) ∧ (∀ t,H (1,t)=β.path t) ∧
        (∀ s,∀ t∈Ioo (0:I) 1,H (s,t)∈S h) ∧
        (∀ s,(H (s,0)).re∈J∧(H (s,0)).im=e) ∧
        ∀ s,(H (s,1)).re∈K∧(H (s,1)).im=f := by
  let γP : Path (γ.path 0) (γ.path 1) := ⟨γ.path,rfl,rfl⟩
  let z : S h := ⟨γ.path a,γ.interior a ⟨ha,hab.trans_lt hb⟩⟩
  let w : S h := ⟨γ.path b,γ.interior b ⟨ha.trans_le hab,hb⟩⟩
  let α : Path (γ.path 0) (z:ℂ) := γP.subpath 0 a
  let μ₀ : Path (z:ℂ) (w:ℂ) := γP.subpath a b
  let ω : Path (w:ℂ) (γ.path 1) := γP.subpath b 1
  have hμ : ∀ t,μ₀ t∈S h := by
    intro t
    have hu : Icc.convexComb a b t∈Icc a b := by
      have he := (Path.range_subpathAux a b)
      have hm : Icc.convexComb a b t∈uIcc a b := by
        rw [←he];exact mem_range_self t
      simpa [uIcc_of_le hab] using hm
    exact γ.interior _ ⟨ha.trans_le hu.1,hu.2.trans_lt hb⟩
  let μ : Path z w := μ₀.codRestrict hμ
  let μp := μ.map cov.continuous
  have hStart : p z∉C := fun he=>hLeft a ⟨ha,le_rfl⟩ ⟨z.2,he⟩
  obtain ⟨v,hHom,hFin⟩ := actual_finite_crossing_path hBox μp hStart
  let vLift := cov.liftPath v.toContinuousMap z v.source
  have hv0 : vLift 0=z := cov.liftPath_zero _ _ _
  have heq : cov.liftPath μp.toContinuousMap z μp.source = μ.toContinuousMap := by
    symm
    exact (cov.eq_liftPath_iff' _).mpr ⟨rfl,μ.source⟩
  have hEnd := cov.liftPath_apply_one_eq_of_homotopicRel hHom z μp.source v.source
  rw [heq] at hEnd
  have hv1 : vLift 1=w := by simpa [vLift] using hEnd.symm
  let ν : Path z w := ⟨vLift,hv0,hv1⟩
  have hν (t : I) : p (ν t)=v t := congrFun (cov.liftPath_lifts v.toContinuousMap z v.source) t
  let ν' := ν.map continuous_subtype_val
  let Γ : Path (γ.path 0) (γ.path 1) := (α.trans ν').trans ω
  have hα (t : I) (ht : 0<t) : α t∈S h∧α t∉stripCut p C := by
    have hta : Icc.convexComb (0:I) a t∈Ioc (0:I) a := by
      change 0<(Icc.convexComb (0:I) a t:I)∧Icc.convexComb (0:I) a t≤a
      have hh : (0:ℝ)<(t:ℝ) := ht
      have hA : (0:ℝ)<(a:ℝ) := ha
      change 0<((Icc.convexComb (0:I) a t: I):ℝ) ∧
        ((Icc.convexComb (0:I) a t:I):ℝ)≤(a:ℝ)
      rw [Icc.coe_convexComb]
      simp
      exact ⟨mul_pos hh hA,mul_le_of_le_one_left hA.le t.2.2⟩
    exact ⟨γ.interior _ ⟨hta.1,hta.2.trans_lt (hab.trans_lt hb)⟩,hLeft _ hta⟩
  have hω (t : I) (ht : t<1) : ω t∈S h∧ω t∉stripCut p C := by
    have htb : Icc.convexComb b (1:I) t∈Ico b (1:I) := by
      have hB : (b:ℝ)<1 := hb
      have hT : (t:ℝ)<1 := ht
      change (b:ℝ)≤((Icc.convexComb b (1:I) t:I):ℝ)∧
        ((Icc.convexComb b (1:I) t:I):ℝ)<1
      rw [Icc.coe_convexComb]
      simp
      constructor
      · nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr hB.le)]
      · nlinarith [mul_pos (sub_pos.mpr hT) (sub_pos.mpr hB)]
    exact ⟨γ.interior _ ⟨(ha.trans_le hab).trans_le htb.1,htb.2⟩,hRight _ htb⟩
  have hInt : ∀ t∈Ioo (0:I) 1,Γ t∈S h := by
    intro t ht
    have ht0 : 0<(t:ℝ) := ht.1
    have ht1 : (t:ℝ)<1 := ht.2
    change ((α.trans ν').trans ω) t∈S h
    rw [Path.trans_apply]
    split_ifs with h
    · rw [Path.trans_apply]
      split_ifs
      · exact (hα _ (by change 0<2*(2*(t:ℝ));linarith)).1
      · exact (ν _).2
    · exact (hω _ (by change 2*(t:ℝ)-1<1;linarith)).1
  let β : ProperIdealPath h e f J K := ⟨Γ.toContinuousMap,hInt,
    by simpa [Γ] using γ.start,by simpa [Γ] using γ.finish⟩
  refine ⟨β,Γ.source,Γ.target,?_,proper_ideal_slide_homotopy hJ hK γ β⟩
  let rescale : I→I := fun t=>⟨((t:ℝ)+1)/4,by constructor <;> linarith [t.2.1,t.2.2]⟩
  change {t : I|t∈Ioo (0:I) 1∧ Γ t∈stripCut p C}.Finite
  apply (hFin.image rescale).subset
  rintro t ⟨ht,hCut⟩
  have ht0 : 0<(t:ℝ) := ht.1
  have ht1 : (t:ℝ)<1 := ht.2
  change ((α.trans ν').trans ω) t∈stripCut p C at hCut
  rw [Path.trans_apply] at hCut
  split_ifs at hCut with h
  · rw [Path.trans_apply] at hCut
    split_ifs at hCut with h'
    · exact False.elim ((hα _ (by change 0<2*(2*(t:ℝ));linarith)).2 hCut)
    · obtain ⟨s,hs⟩ := hCut
      have he : p (ν ⟨2*(2*(t:ℝ))-1,by constructor <;> linarith⟩)∈C := hs
      rw [hν] at he
      refine ⟨_,he,?_⟩
      apply Subtype.ext
      dsimp [rescale]
      ring
  · exact False.elim ((hω _ (by change 2*(t:ℝ)-1<1;linarith)).2 hCut)

end GeneralMultibrot.CanonicalIdeal
