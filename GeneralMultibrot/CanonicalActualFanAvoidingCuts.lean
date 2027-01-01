/-
Private general-degree Multibrot. A true attached fan has a genuine
simply connected avoiding neighborhood containing the full small
coarse ordinary cap even after excluding every one of a finite family
of completed physical cusp/vertical traces. Each trace lands away
from the fan-tip and is disjoint from the fan; the common ordinary
direction is distinct by actual landed-access uniqueness. The
actual coarse mark ray is truncated at its genuine first outer exit.
-/
module
public import GeneralMultibrot.CanonicalActualFanPrefixAvoiding
public import GeneralMultibrot.CanonicalLandedArcMark
public import GeneralMultibrot.CanonicalFanAvoidingPhysical
public import GeneralMultibrot.TauCeti.Topology.Order.Interval

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1800000

/-- A fan's genuine small ordinary cap survives simultaneous removal
of finitely many actual completed physical traces, including the
chosen forbidden vertical arc and the coarse marked ray boundary.
The resulting D is inside the prescribed actual W. -/
theorem actual_fan_avoid_finite_traces {ι : Type*} [Finite ι] {K G W B : Set ℂ}
    {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    (hK : IsCompact K) (hG : IsCompact G) (hGc : IsPreconnected G) (hGn : G.Nontrivial)
    (hfull : IsPreconnected (K∪G)ᶜ) {p q : ℂ} (ha : K∩G={p})
    (hq : ‖q‖=1) (hGB : G\{p}⊆B) (hBK : B⊆Kᶜ)
    (hside : ∀ w∈closure (θ '' B),‖w‖=1→w=q)
    (hW : IsOpen W) (hKW : K⊆W) (hGW : G⊆W)
    {γ : ℝ→ℂ} (hγ : Continuous γ) (hγp : γ 0=p)
    (hγout : ∀ t∈Ioc 0 1,γ t∈Kᶜ)
    (hγB : ∀ t∈Ioc 0 1,γ t∈closure B)
    (η : ι→ℝ→ℂ) (hη : ∀ i,Continuous (η i)) (hη0 : ∀ i,η i 0∈K)
    (hηp : ∀ i,η i 0≠p) (hηout : ∀ i,∀ t∈Ioc 0 1,η i t∈Kᶜ)
    (hηG : ∀ i,Disjoint G (η i '' Icc 0 1)) :
    ∃ D : Set ℂ,IsOpen D∧IsSimplyConnected D∧G\{p}⊆D∧
      D⊆(W\K)\(⋃ i,η i '' Icc 0 1)∧
      ∃ δ>0,φ '' (ball q δ\closedBall (0:ℂ) 1)⊆D := by
  let H := ⋃ i,η i '' Icc (0:ℝ) 1
  have hp : p∈K := by
    have h : p∈K∩G := ha ▸ mem_singleton p
    exact h.1
  have hH : IsClosed H := isClosed_iUnion_of_finite fun i=>(isCompact_Icc.image (hη i)).isClosed
  have hGH : Disjoint G H := by
    rw [disjoint_left]
    intro z hz hzH
    obtain ⟨i,hi⟩ := mem_iUnion.mp hzH
    exact disjoint_left.mp (hηG i) hz hi
  have hEq : θ '' (H\K)=⋃ i,θ '' ((η i '' Icc (0:ℝ) 1)\K) := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hw.1
      exact mem_iUnion.mpr ⟨i,w,⟨hi,hw.2⟩,rfl⟩
    · intro h
      obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp h
      exact ⟨w,⟨mem_iUnion.mpr ⟨i,hw.1⟩,hw.2⟩,rfl⟩
  have hqH : q∉closure (θ '' (H\K)) := by
    rw [hEq,closure_iUnion_of_finite]
    intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact distinct_vertical_trace_avoids_fan_mark E hK hγ (hη i) (hγp.symm ▸ hp) (hη0 i)
      hγout (hηout i) hγB hBK (hγp ▸ Ne.symm (hηp i)) hq hside hi
  exact physical_fan_avoiding_domain_with_cap E hK hG hGc hGn hfull
    ha hq (image_mono hGB) hside hW hKW hGW hH hGH hqH

/-- The actual first exit of a complete landed physical ray from the
chosen small O, not an artificial radial segment. Parameter scaling
does not alter its genuine coarse ordinary phase. -/
theorem actual_landed_ray_first_exit {K U : Set ℂ} {θ : ℂ→ℂ}
    (hU : IsOpen U) (hKU : K⊆U) {r : ℝ→ℂ} (hr : Continuous r)
    (hr0 : r 0∈K) (hrout : ∀ t>0,r t∈Kᶜ) (hrI : InjOn r (Ioi 0))
    (hrExit : ∃ t>0,r t∉U) {q : ℂ}
    (hrPhase : Tendsto (θ∘r) (𝓝[>] (0:ℝ)) (𝓝 q)) :
    ∃ η : ℝ→ℂ,Continuous η∧η 0∈K∧η 1∈frontier U∧
      MapsTo η (Ioo 0 1) (U\K)∧InjOn η (Ioo 0 1)∧
      Tendsto (θ∘η) (𝓝[>] (0:ℝ)) (𝓝 q)∧
      η '' Icc 0 1⊆r '' Ici 0 := by
  obtain ⟨t,ht,htout⟩ := hrExit
  obtain ⟨T,hT,hT0,hTU,hTcl,hBefore⟩ := hU.exists_first_exit hr.continuousOn (hKU hr0)
    ⟨t,⟨ht.le,le_rfl⟩,htout⟩
  let η : ℝ→ℂ := fun s=>r (s*T)
  have ηc : Continuous η := hr.comp (continuous_id.mul_const _)
  have η0 : η 0∈K := by simpa [η] using hr0
  have η1 : η 1∈frontier U := by
    rw [frontier,hU.interior_eq]
    simpa [η] using (show r T∈closure U\U from ⟨hTcl,hTU⟩)
  have ηm : MapsTo η (Ioo 0 1) (U\K) := by
    intro s hs
    exact ⟨hBefore _ ⟨(mul_pos hs.1 hT0).le,mul_lt_of_lt_one_left hT0 hs.2⟩,hrout _ (mul_pos hs.1 hT0)⟩
  have ηI : InjOn η (Ioo 0 1) := by
    intro s hs v hv he
    exact mul_right_cancel₀ hT0.ne' (hrI (mul_pos hs.1 hT0) (mul_pos hv.1 hT0) he)
  have hS : Tendsto (fun s:ℝ=>s*T) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun s:ℝ=>s*T) := continuous_id.mul_const _
      simpa using ((hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos hs hT0
  refine ⟨η,ηc,η0,η1,ηm,ηI,hrPhase.comp hS,?_⟩
  rintro z ⟨s,hs,rfl⟩
  exact ⟨s*T,mul_nonneg hs.1 hT0.le,rfl⟩

end GeneralMultibrot.CanonicalFullContinuum
