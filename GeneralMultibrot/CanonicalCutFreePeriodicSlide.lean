/-
Private general-degree Multibrot. Actual cut-free low peripheral
flower slide for AL 6.4: replace the original lower proper tail by
the straight tail from any prescribed ideal marker on the same
whole inverse island. The far marked end is fixed; actual cut
crossing count never increases.
-/
module
public import GeneralMultibrot.CanonicalProperFiniteCrossings
public import GeneralMultibrot.CanonicalProperAvoidanceSplice
public import GeneralMultibrot.CanonicalActualPeriodicLocalDegree

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- True physical low collar missing a closed old cut Γ whenever the
entire designated inverse island is compact and disjoint from Γ. -/
theorem actual_cut_free_physical_low {K Y G : Set ℂ} {P : ℂ→ℂ} {h : ℝ}
    (A : AF Y (𝓝ˢ K) P h) (hG : IsClosed G) (hKG : Disjoint K G) :
    ∃ δ>0,∀ z∈S h,z.im<δ→P z∉G := by
  have hKc : K⊆Gᶜ := fun z hz=>fun he=>disjoint_left.mp hKG hz he
  exact A.low Gᶜ (hG.isOpen_compl.mem_nhdsSet.mpr hKc)

/-- Actual full peripheral ideal slide with the original far class
and no increase of true physical cut crossings. No uniform local
connectedness or continuous physical boundary parametrization. -/
theorem actual_cut_free_lower_periodic_slide {h f : ℝ} {J : Set ℝ}
    {X : Type*} [TopologicalSpace X] {p : S h→X} {C : Set X}
    (hJ : Convex ℝ J) (α : ProperIdealPath h 0 f univ J) (hFin : ProperFiniteCutTimes p C α)
    {δ : ℝ} (hδ : 0<δ) (hLow : ∀ z : S h,(z:ℂ).im<δ→p z∉C) (x : ℝ) :
    ∃ β : ProperIdealPath h 0 f univ J,β.path 0=(x:ℂ)∧β.path 1=α.path 1∧
      ProperFiniteCutTimes p C β∧
      {t : I|t∈Ioo 0 1∧β.path t∈stripCut p C}.ncard≤
        {t : I|t∈Ioo 0 1∧α.path t∈stripCut p C}.ncard∧
      ∃ H : C(I×I,ℂ),
        (∀ t,H (0,t)=α.path t)∧(∀ t,H (1,t)=β.path t)∧
        (∀ s,∀ t∈Ioo (0:I) 1,H (s,t)∈S h)∧
        (∀ s,(H (s,0)).im=0)∧
        ∀ s,(H (s,1)).re∈J∧(H (s,1)).im=f := by
  have hEv : ∀ᶠ t : I in 𝓝 (0:I),(α.path t).im<δ := by
    have h := (continuous_im.comp α.path.continuous).continuousAt (x:=(0:I)) |>.tendsto
    exact h.eventually (gt_mem_nhds (by change (α.path 0).im<δ;rw [α.start.2];exact hδ))
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp hEv
  let u := min ε 1/2
  have hu : 0<u := half_pos (lt_min hε one_pos)
  have huε : u<ε := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_left _ _)
  have hu1 : u<1 := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_right _ _)
  let a : I := ⟨u,hu.le,hu1.le⟩
  have ha : 0<a := hu
  have ha1 : a<1 := hu1
  have haδ : (α.path a).im<δ := by
    apply hεB
    change dist u (0:ℝ)<ε
    simpa [Real.dist_eq,abs_of_pos hu] using huε
  let z : S h := ⟨α.path a,α.interior a ⟨ha,ha1⟩⟩
  let lo := min x (z:ℂ).re
  let hi := max x (z:ℂ).re
  have hx : x∈Icc lo hi := ⟨min_le_left _ _,le_max_left _ _⟩
  have hz : (z:ℂ)∈lowRect lo hi δ :=
    ⟨⟨min_le_right _ _,le_max_right _ _⟩,⟨z.2.1,haδ⟩⟩
  obtain ⟨tail,hTail⟩ := actual_low_proper_tail (p:=p) (D:=Cᶜ) hx hz
    (fun y hy=>hLow y hy.2.2)
  let γ : Path (α.path 0) (α.path 1) := ⟨α.path,rfl,rfl⟩
  let ω : Path (z:ℂ) (α.path 1) := γ.subpath a 1
  have hω (t : I) (ht : t<1) : Icc.convexComb a (1:I) t∈Ioo (0:I) 1 := by
    change 0<((Icc.convexComb a (1:I) t:I):ℝ)∧((Icc.convexComb a (1:I) t:I):ℝ)<1
    have hT : (t:ℝ)<1 := ht
    have hA : 0<(a:ℝ) := ha
    have hA1 : (a:ℝ)<1 := ha1
    rw [Icc.coe_convexComb]
    simp
    constructor
    · nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr hA1.le)]
    · nlinarith [mul_pos (sub_pos.mpr hT) (sub_pos.mpr hA1)]
  let Γ : Path (x:ℂ) (α.path 1) := tail.trans ω
  have hInt : ∀ t∈Ioo (0:I) 1,Γ t∈S h := by
    intro t ht
    have ht0 : 0<(t:ℝ) := ht.1
    have ht1 : (t:ℝ)<1 := ht.2
    change (tail.trans ω) t∈S h
    rw [Path.trans_apply]
    split_ifs with h
    · exact (hTail _ (by change 0<2*(t:ℝ);linarith)).choose
    · exact α.interior _ (hω _ (by change 2*(t:ℝ)-1<1;linarith))
  let β : ProperIdealPath h 0 f univ J := ⟨Γ.toContinuousMap,hInt,
    by simp [Γ],by simpa [Γ] using α.finish⟩
  let Cα : Set I := {t|t∈Ioo 0 1∧α.path t∈stripCut p C}
  let Cβ : Set I := {t|t∈Ioo 0 1∧β.path t∈stripCut p C}
  let g : I→I := fun t=>if b : 1/2<(t:ℝ) then
    Icc.convexComb a (1:I) ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.2.2]⟩ else a
  have hGC (t : I) (ht : t∈Cβ) : 1/2<(t:ℝ)∧g t∈Cα := by
    have ht0 : 0<(t:ℝ) := ht.1.1
    have ht1 : (t:ℝ)<1 := ht.1.2
    have hCut := ht.2
    change (tail.trans ω) t∈stripCut p C at hCut
    rw [Path.trans_apply] at hCut
    split_ifs at hCut with b
    · obtain ⟨hh,hc⟩ := hTail ⟨2*(t:ℝ),by constructor <;> linarith⟩
        (by change 0<2*(t:ℝ);linarith)
      obtain ⟨hh',hCut⟩ := hCut
      exact False.elim (hc hCut)
    · have hb : 1/2<(t:ℝ) := lt_of_not_ge b
      refine ⟨hb,?_⟩
      dsimp [g]
      rw [dif_pos hb]
      exact ⟨hω _ (by change 2*(t:ℝ)-1<1;linarith),hCut⟩
  have hGI : InjOn g Cβ := by
    intro u hu v hv hEq
    have hu' := (hGC u hu).1
    have hv' := (hGC v hv).1
    dsimp [g] at hEq
    rw [dif_pos hu',dif_pos hv'] at hEq
    have h := congrArg Subtype.val hEq
    simp only [Icc.coe_convexComb] at h
    apply Subtype.ext
    have ha' : 0<1-(a:ℝ) := sub_pos.mpr ha1
    have heq : (1-(a:ℝ))*(2*(u:ℝ)-1)=(1-(a:ℝ))*(2*(v:ℝ)-1) := by
      simp at h
      linarith
    have := mul_left_cancel₀ ha'.ne' heq
    linarith
  have hMap : MapsTo g Cβ Cα := fun t ht=>(hGC t ht).2
  refine ⟨β,Γ.source,Γ.target,?_,?_,?_⟩
  · exact Set.Finite.of_injOn hMap hGI hFin
  · exact Set.ncard_le_ncard_of_injOn g hMap hGI hFin
  · obtain ⟨H,H0,H1,HI,Hleft,Hright⟩ := proper_ideal_slide_homotopy convex_univ hJ α β
    exact ⟨H,H0,H1,HI,fun s=>(Hleft s).2,Hright⟩

end GeneralMultibrot.CanonicalFullContinuum
