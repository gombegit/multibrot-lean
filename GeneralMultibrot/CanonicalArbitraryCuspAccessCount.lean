/-
Private general-degree Multibrot. Count actual accessible ordinary
directions at a finite-petal cusp, for arbitrary simple physical
access paths (not only rays that already have radial limits).
Distinct circular limits give disjoint angular windows; truncate each
path at one common actual equipotential and continue radially. The
preceding actual occupied-wedge count then applies.
-/
module
public import GeneralMultibrot.CanonicalFiniteCuspAccessCount
public import GeneralMultibrot.CanonicalAccessArmCompletion

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PrimitiveHullInversion (stripExp)
set_option maxHeartbeats 1800000

/-- A finite family of distinct intrinsic angular limits selects
genuinely disjoint small circular windows. -/
lemma finite_distinct_direction_windows {m : ℕ} (hm : 2≤m) {v : Fin m→ℂ}
    (hv : Injective v) :
    ∃ ε : ℝ,0<ε ∧ Pairwise fun i j=>Disjoint (ball (v i) ε) (ball (v j) ε) := by
  classical
  let D := (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij=>ij.1≠ij.2)
  have hD : D.Nonempty := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp [D]⟩
  obtain ⟨ij,hij,hMin⟩ := Finset.exists_min_image D (fun ij=>dist (v ij.1) (v ij.2)) hD
  have hne : ij.1≠ij.2 := (Finset.mem_filter.mp hij).2
  let a := dist (v ij.1) (v ij.2)
  have ha : 0<a := dist_pos.mpr fun he=>hne (hv he)
  refine ⟨a/3,by positivity,?_⟩
  intro i j hij
  rw [disjoint_left]
  intro z hzi hzj
  have hDij : (i,j)∈D := by simp [D,hij]
  have hA : a≤dist (v i) (v j) := hMin _ hDij
  have h₁ := mem_ball.mp hzi
  have h₂ := mem_ball.mp hzj
  linarith [dist_triangle (v i) z (v j),dist_comm (v i) z]

/-- Sort a finite set of real angles in [0,1) in increasing order,
retaining actual indices, and append the exact first angle plus one. -/
theorem normalized_finite_phase_order {m : ℕ} (hm : 0<m)
    {a : Fin m→ℝ} (ha : Injective a)
    (ha0 : ∀ i,0≤a i) (ha1 : ∀ i,a i<1) :
    ∃ σ : Fin m→Fin m,Injective σ ∧ ∃ r : ℕ→ℝ,
      (∀ i : Fin m,r i=a (σ i))∧(∀ i<m,r i<r (i+1))∧r m=r 0+1 := by
  classical
  let D := Finset.univ.image a
  have hD : D.card=m := by rw [Finset.card_image_of_injective _ ha];simp
  let b := D.orderEmbOfFin hD
  have hbD (i : Fin m) : b i∈D := D.orderEmbOfFin_mem hD i
  have hA (i : Fin m) : ∃ j : Fin m,a j=b i := by
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp (hbD i)
    exact ⟨j,he⟩
  choose σ hσ using hA
  have hσI : Injective σ := by
    intro i j he
    exact b.injective (by rw [←hσ i,←hσ j,he])
  let r : ℕ→ℝ := fun n=>if h:n<m then b ⟨n,h⟩ else b ⟨0,hm⟩+1
  have hr (i : Fin m) : r i=a (σ i) := by simp [r,i.isLt,←hσ]
  refine ⟨σ,hσI,r,hr,?_,by simp [r,hm]⟩
  intro i hi
  by_cases hj : i+1<m
  · simp only [r,dif_pos hi,dif_pos hj]
    exact b.strictMono (by change i < i + 1;omega)
  · simp only [r,dif_pos hi,dif_neg hj]
    have h₁ := ha1 (σ ⟨i,hi⟩)
    have h₀ := ha0 (σ ⟨0,hm⟩)
    rw [hσ] at h₁
    rw [hσ] at h₀
    linarith

/-- Genuine finite arbitrary cusp access count: distinct intrinsic
directions of actual simple landed access paths at p inject into
actual punctured connected petals. No LC or symbolic accesses. -/
theorem actual_arbitrary_cusp_access_count {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) {p : ℂ} (hp : p∈K)
    {m q : ℕ} (hm : 2≤m)
    (γ : Fin m→ℝ→ℂ) (hc : ∀ i,Continuous (γ i))
    (h0 : ∀ i,γ i 0=p) (hO : ∀ i t,t∈Ioc 0 1→γ i t∈Kᶜ)
    (hI : ∀ i,InjOn (γ i) (Icc 0 1))
    (v : Fin m→ℂ) (hv : Injective v) (hvN : ∀ i,‖v i‖=1)
    (hLim : ∀ i,Tendsto (θ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (v i)))
    (Q : Fin q→Set ℂ) (hQ : ∀ j,IsPreconnected (Q j)) (hCover : ⋃ j,Q j=K\{p}) :
    m≤q := by
  classical
  obtain ⟨ε,hε,hDis⟩ := finite_distinct_direction_windows hm hv
  have hDLim (i : Fin m) : Tendsto (intrinsicDirection∘θ∘γ i)
      (𝓝[>] (0:ℝ)) (𝓝 (v i)) := by
    have hD : ContinuousAt intrinsicDirection (v i) := by
      unfold intrinsicDirection
      refine continuousAt_id.div
        (continuous_ofReal.comp continuous_norm).continuousAt ?_
      simp [hvN]
    have he : intrinsicDirection (v i)=v i := by simp [intrinsicDirection,hvN]
    simpa [he] using hD.tendsto.comp (hLim i)
  have hT (i : Fin m) : ∃ T : ℝ,0<T∧T≤1∧
      ∀ t∈Ioc 0 T,intrinsicDirection (θ (γ i t))∈ball (v i) ε := by
    obtain ⟨δ,hδ,hh⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hDLim i) ε hε
    let T := min δ 1/2
    have hT0 : 0<T := half_pos (lt_min hδ one_pos)
    have hTδ : T<δ := (half_lt_self (lt_min hδ one_pos)).trans_le (min_le_left _ _)
    have hT1 : T≤1 := ((half_lt_self (lt_min hδ one_pos)).trans_le (min_le_right _ _)).le
    refine ⟨T,hT0,hT1,?_⟩
    intro t ht
    apply mem_ball.mpr
    exact hh ht.1 (by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1];exact ht.2.trans_lt hTδ)
  choose T hT using hT
  have hN (i : Fin m) : 1<‖θ (γ i (T i))‖ := E.theta_maps (hO i _ ⟨(hT i).1,(hT i).2.1⟩)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,by omega⟩,by simp⟩
  obtain ⟨i₀,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun i=>‖θ (γ i (T i))‖) hne
  let H := Real.log ‖θ (γ i₀ (T i₀))‖/2
  have hH : 0<H := half_pos (Real.log_pos (hN i₀))
  have hTop (i : Fin m) : Real.exp H<‖θ (γ i (T i))‖ := by
    calc Real.exp H<Real.exp (Real.log ‖θ (γ i₀ (T i₀))‖) :=
        Real.exp_lt_exp.mpr (half_lt_self (Real.log_pos (hN i₀)))
      _=‖θ (γ i₀ (T i₀))‖ := Real.exp_log (zero_lt_one.trans (hN i₀))
      _≤‖θ (γ i (T i))‖ := hmin _ (Finset.mem_univ _)
  have hComplete (i : Fin m) : ∃ r : ℝ,0≤r∧r<1∧∃ A : FarAccessArm K φ θ p H r,
      A.phase=v i ∧ ∀ t>0,intrinsicDirection (θ (A.f t))∈ball (v i) ε :=
    actual_complete_access_arm E hK hp (hc i) (h0 i) (hT i).1 hH
      (fun t ht=>hO i t ⟨ht.1,ht.2.trans (hT i).2.1⟩)
      ((hI i).mono (Icc_subset_Icc_right (hT i).2.1))
      (hvN i) (hLim i) (hTop i) (hT i).2.2
  choose a ha0 ha1 A hA hAW using hComplete
  have hAD : Pairwise fun i j=>Disjoint ((A i).f '' Ioi 0) ((A j).f '' Ioi 0) := by
    intro i j hij
    rw [disjoint_left]
    rintro z ⟨t,ht,rfl⟩ ⟨s,hs,he⟩
    exact disjoint_left.mp (hDis hij) (hAW _ _ ht) (he ▸ hAW _ _ hs)
  have haI : Injective a := by
    intro i j he
    by_contra hne
    have hF : (A i).f H=(A j).f H := by rw [(A i).far _ le_rfl,(A j).far _ le_rfl,he]
    exact disjoint_left.mp (hAD hne) ⟨H,hH,hF⟩ ⟨H,hH,rfl⟩
  obtain ⟨σ,hσ,r,hr,hlt,hperiod⟩ := normalized_finite_phase_order (by omega) haI ha0 ha1
  let B (i : Fin m) : FarAccessArm K φ θ p H (r i) :=
    ⟨(A (σ i)).f,(A (σ i)).cont,(A (σ i)).zero,(A (σ i)).out,(A (σ i)).inj,
      (A (σ i)).phase,(A (σ i)).dir,(A (σ i)).near,fun t ht=>by rw [hr i];exact (A (σ i)).far t ht⟩
  have hBF (i : Fin m) : (B i).f=(A (σ i)).f := rfl
  have hBP (i : Fin m) : (B i).phase=v (σ i) := hA _
  apply actual_finite_cusp_access_count E hK hp hm hH r hlt hperiod B ?_ ?_ Q hQ hCover
  · intro i j hij
    rw [hBF,hBF]
    exact hAD (fun he=>hij (hσ he))
  · intro i j he
    change (B i).phase=(B j).phase at he
    rw [hBP,hBP] at he
    exact hσ (hv he)

end GeneralMultibrot.CanonicalFullContinuum
