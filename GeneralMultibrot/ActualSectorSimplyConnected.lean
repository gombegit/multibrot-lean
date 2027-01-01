/-
The genuine dynamical sectors bounded by a landed ray pair are simply
connected; this uses the actual unbounded connected physical cut and
the checked planar no-holes theorem, not a model sector.
-/
module
public import GeneralMultibrot.ActualDynamicalRaySectors
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.SimplyConnected
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.LittleCycleFullness
namespace GeneralMultibrot.ActualSectorSimplyConnected
set_option maxHeartbeats 1000000

theorem unbounded_height_curve {r : ℝ→ℂ} {g : ℂ→ℝ}
    (hg : Continuous g) (hgr : ∀ t≥0,g (r t)=t) : ¬ Bornology.IsBounded (r '' Ici 0) := by
  intro h
  obtain ⟨R,hR⟩ := h.exists_norm_le
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:ℂ) R).image hg).isBounded.exists_norm_le
  let t := |B|+1
  have ht : 0≤t := by dsimp [t]; positivity
  have hz : r t∈r '' Ici 0 := ⟨t,ht,rfl⟩
  have hzR : r t∈closedBall (0:ℂ) R := mem_closedBall_zero_iff.mpr (hR (r t) hz)
  have h := hB _ ⟨r t,hzR,rfl⟩
  rw [hgr t ht,Real.norm_of_nonneg ht] at h
  dsimp [t] at h
  linarith [le_abs_self B]

theorem actual_completed_ray_unbounded {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {a : ℝ} {q : ℂ}
    (hland : Tendsto (fun u=>ActualRayStripPullback.physicalStrip hd c (u,a)) (𝓝[>] 0) (𝓝 q)) :
    ¬ Bornology.IsBounded (actualClosedRay hd c a q) :=
  unbounded_height_curve (r:=completedRay hd c a q) (g:=greenPotential d c)
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id))
    (completedRay_green hd hc hland)

/-- Every nonempty genuine component off a landed ray pair is simply
    connected. No local trace at the landing point is presumed. -/
theorem actual_ray_pair_sector_simplyConnected {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {A B : ℝ} {q x : ℂ}
    (hlandA : Tendsto (fun u=>ActualRayStripPullback.physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>ActualRayStripPullback.physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q))
    (hx : x∉actualClosedRay hd c A q ∪ actualClosedRay hd c B q) :
    IsSimplyConnected (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ x) := by
  let G := actualClosedRay hd c A q ∪ actualClosedRay hd c B q
  let U := connectedComponentIn Gᶜ x
  have hGclosed : IsClosed G := (actual_closed_pair_line hd hc hlandA hlandB).1
  have hAcon : IsPreconnected (actualClosedRay hd c A q) :=
    isPreconnected_Ici.image _ (completedRay_continuous hd hc hlandA).continuousOn
  have hBcon : IsPreconnected (actualClosedRay hd c B q) :=
    isPreconnected_Ici.image _ (completedRay_continuous hd hc hlandB).continuousOn
  have hqA : q∈actualClosedRay hd c A q := ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hqB : q∈actualClosedRay hd c B q := ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hGcon : IsConnected G :=
    ⟨⟨q,Or.inl hqA⟩,hAcon.union q hqA hqB hBcon⟩
  have hUf : IsPreconnected Uᶜ := CutTopology.compl_comp_preconn hGclosed hGcon x
  have hGsub : G⊆Uᶜ := fun z hz hzU => connectedComponentIn_subset _ _ hzU hz
  have hUb : ¬ Bornology.IsBounded Uᶜ := fun h =>
    actual_completed_ray_unbounded hd hc hlandA (h.subset (subset_union_left.trans hGsub))
  have hU : IsConnected U := ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩
  exact TauCeti.isSimplyConnected_of_filledHull_subset hGclosed.isOpen_compl.connectedComponentIn hU
    (TauCeti.filledHull_eq_self hUf hUb).le

end GeneralMultibrot.ActualSectorSimplyConnected
