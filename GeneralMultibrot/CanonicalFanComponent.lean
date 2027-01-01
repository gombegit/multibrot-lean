/-
Private general-degree Multibrot. Actual topology of a compact fan attached
at one point of a round ideal hole. A boundary-bumping argument after the
actual exponential collar shows that the entire punctured fan belongs to
one simply connected component of an avoiding neighborhood. No local
connectivity of the physical compact fan or its attached continuum is used.
-/
module
public import GeneralMultibrot.WholeCopy
public import GeneralMultibrot.CanonicalFullContinuumExterior

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum

/-- Components of a bounded open planar set with connected complement
are individually simply connected. The statement does not presume the
open set itself connected. -/
theorem simply_connected_component_full_complement {U : Set ℂ} (hU : IsOpen U)
    (hUb : IsBounded U) (hFull : IsPreconnected Uᶜ) {x : ℂ} (hx : x∈U) :
    IsSimplyConnected (connectedComponentIn U x) := by
  let C := connectedComponentIn U x
  have hC : IsOpen C := hU.connectedComponentIn
  have hCU : C⊆U := connectedComponentIn_subset _ _
  have hF : ¬IsBounded Uᶜ := fun hb=>NormedSpace.unbounded_univ ℝ ℂ (by simpa using hUb.union hb)
  have hFU : TauCeti.filledHull U⊆U := by
    intro z hz
    by_contra hn
    have e : connectedComponentIn Uᶜ z=Uᶜ := hFull.connectedComponentIn hn
    exact hF (e ▸ (TauCeti.mem_filledHull_iff.mp hz))
  refine TauCeti.isSimplyConnected_of_filledHull_subset hC
    ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩ ?_
  intro z hz
  by_contra hzC
  have hzU := hFU (TauCeti.filledHull_mono hCU hz)
  let D := connectedComponentIn U z
  have hD : IsOpen D := hU.connectedComponentIn
  have hDb : IsBounded D := hUb.subset (connectedComponentIn_subset _ _)
  have hDn : D≠univ := fun e=>NormedSpace.unbounded_univ ℝ ℂ (e ▸ hDb)
  have hDC : D⊆Cᶜ := fun w hw hwC=>by
    have e : D=C := (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwC).symm
    have hzD : z∈D := mem_connectedComponentIn hzU
    rw [e] at hzD
    exact hzC hzD
  have hDcl : closure D⊆Cᶜ := closure_minimal hDC hC.isClosed_compl
  obtain ⟨w,hw⟩ := (nonempty_frontier_iff.mpr ⟨⟨z,mem_connectedComponentIn hzU⟩,hDn⟩)
  have hwU : w∉U := TauCeti.frontier_connectedComponentIn_subset_compl hU z hw
  have hwD : w∈closure D := frontier_subset_closure hw
  have hwC : w∈connectedComponentIn Cᶜ z :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hzU)) hDcl hwD
  have hwH := (TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hwC).mpr hz
  exact hwU (hFU (TauCeti.filledHull_mono hCU hwH))

/-- Connected collar cap at a point of the unit circle, constructed from
an actual local complex exponential. It contains a full punctured
exterior neighborhood of the point. -/
theorem circular_cap {O : Set ℂ} (hO : IsOpen O) {p : ℂ} (hp : p∈O)
    (hpN : ‖p‖=1) :
    ∃ A : Set ℂ,IsPreconnected A ∧ A.Nonempty ∧ A⊆O\closedBall (0:ℂ) 1 ∧
      ∃ δ>0,ball p δ\closedBall (0:ℂ) 1⊆A := by
  let f : ℂ→ℂ := fun z=>p*exp z
  have f0 : f 0=p := by simp [f]
  have fc : Continuous f := by dsimp [f]; fun_prop
  have h := fc.continuousAt.preimage_mem_nhds (show O∈𝓝 (f 0) by rw [f0]; exact hO.mem_nhds hp)
  obtain ⟨r,hr,hrO⟩ := Metric.mem_nhds_iff.mp h
  let B := ball (0:ℂ) r∩{z : ℂ|0<z.re}
  let A := f '' B
  have hBc : IsPreconnected B := ((convex_ball _ _).inter ((convex_Ioi 0).linear_preimage Complex.reLm)).isPreconnected
  have hBn : B.Nonempty := ⟨((r/2:ℝ):ℂ),⟨mem_ball_zero_iff.mpr (by rw [norm_real,Real.norm_of_nonneg (half_pos hr).le]; linarith),by simpa using half_pos hr⟩⟩
  have fn : ∀ z,‖f z‖=Real.exp z.re := by intro z; dsimp [f]; rw [norm_mul,hpN,one_mul,norm_exp]
  have hAB : A⊆O\closedBall (0:ℂ) 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨hrO hz.1,fun he=>not_le_of_gt (by rw [fn,Real.one_lt_exp_iff]; exact hz.2) (mem_closedBall_zero_iff.mp he)⟩
  have hd : HasStrictDerivAt f p 0 := by
    have H := (Complex.hasStrictDerivAt_exp (0:ℂ)).const_mul p
    simpa [f] using H
  have hp0 : p≠0 := norm_ne_zero_iff.mp (by rw [hpN]; norm_num)
  have hV : f '' ball (0:ℂ) r∈𝓝 p := by
    rw [← f0,← hd.map_nhds_eq hp0]
    exact image_mem_map (ball_mem_nhds _ hr)
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨A,hBc.image _ fc.continuousOn,hBn.image _,hAB,δ,hδ,fun w hw=>?_⟩
  obtain ⟨z,hz,rfl⟩ := hδV hw.1
  refine ⟨z,⟨hz,?_⟩,rfl⟩
  have h' : 1<‖f z‖ := lt_of_not_ge (fun e=>hw.2 (mem_closedBall_zero_iff.mpr e))
  rwa [fn,Real.one_lt_exp_iff] at h'

/-- Actual one-point fan on a round hole: a single open *component* of
O outside the hole contains every point of the fan except the attachment
point. If the complement of O is connected and meets the hole, that
component is simply connected. -/
theorem attached_fan_component_with_cap {F O : Set ℂ} (hF : IsCompact F) (hFc : IsPreconnected F)
    (hO : IsOpen O) (hOb : IsBounded O) (hOF : F⊆O) (hOc : IsPreconnected Oᶜ)
    (hmeet : (Oᶜ∩closedBall (0:ℂ) 1).Nonempty) {p : ℂ} (hp : p∈F) (hpN : ‖p‖=1)
    (hatt : ∀ z∈F,z∈closedBall (0:ℂ) 1→z=p) :
    ∃ C : Set ℂ,IsOpen C ∧ IsSimplyConnected C ∧ C⊆O\closedBall (0:ℂ) 1 ∧ F\{p}⊆C ∧
      ∃ δ>0, ball p δ\closedBall (0:ℂ) 1⊆C := by
  let U := O\closedBall (0:ℂ) 1
  have hU : IsOpen U := hO.sdiff isClosed_closedBall
  have hUb : IsBounded U := hOb.subset sdiff_subset
  have hFull : IsPreconnected Uᶜ := by
    rw [show Uᶜ=Oᶜ∪closedBall (0:ℂ) 1 by ext z; simp [U]; tauto]
    exact IsPreconnected.union' hmeet hOc (convex_closedBall _ _).isPreconnected
  obtain ⟨A,hAc,hAn,hAU,δ,hδ,hδA⟩ := circular_cap hO (hOF hp) hpN
  obtain ⟨a,ha⟩ := hAn
  let C := connectedComponentIn U a
  have hAC : A⊆C := hAc.subset_connectedComponentIn ha hAU
  have hC : IsOpen C := hU.connectedComponentIn
  refine ⟨C,hC,simply_connected_component_full_complement hU hUb hFull (hAU ha),connectedComponentIn_subset _ _,?_,⟨δ,hδ,hδA.trans hAC⟩⟩
  intro x hx
  let ε := min (dist x p/2) (δ/2)
  have hxne : x≠p := hx.2
  have hε : 0<ε := by dsimp [ε]; exact lt_min (half_pos (dist_pos.mpr hxne)) (half_pos hδ)
  have hεδ : ε<δ := (min_le_right _ _).trans_lt (by linarith)
  have hεx : ε≤dist x p := (min_le_left _ _).trans (by linarith [dist_nonneg (x:=x) (y:=p)])
  obtain ⟨K,hKF,hKc,hKcn,hxK,hlev,z,hzK,hzlev⟩ :=
    GeneralMultibrot.WholeCopy.bump hF hFc (u:=fun z=> -dist z p) (by fun_prop) hx.1 hp
      (ρ:=-ε) (by linarith) (by simpa using hε.le)
  have hKU : K⊆U := fun z hz=>⟨hOF (hKF hz),fun hzD=>by
    have e := hatt _ (hKF hz) hzD
    have h := hlev _ hz
    rw [e,dist_self] at h
    linarith⟩
  have hzδ : z∈ball p δ := by
    rw [mem_ball]
    change -dist z p= -ε at hzlev
    linarith
  have hzA := hδA ⟨hzδ,(hKU hzK).2⟩
  have hzC := hAC hzA
  have hCz := hKcn.subset_connectedComponentIn hzK hKU
  rw [← connectedComponentIn_eq hzC] at hCz
  exact hCz hxK

/-- Version forgetting the full marked exterior cap. -/
theorem attached_fan_component {F O : Set ℂ} (hF : IsCompact F) (hFc : IsPreconnected F)
    (hO : IsOpen O) (hOb : IsBounded O) (hOF : F⊆O) (hOc : IsPreconnected Oᶜ)
    (hmeet : (Oᶜ∩closedBall (0:ℂ) 1).Nonempty) {p : ℂ} (hp : p∈F) (hpN : ‖p‖=1)
    (hatt : ∀ z∈F,z∈closedBall (0:ℂ) 1→z=p) :
    ∃ C : Set ℂ,IsOpen C ∧ IsSimplyConnected C ∧ C⊆O\closedBall (0:ℂ) 1 ∧ F\{p}⊆C := by
  obtain ⟨C,h1,h2,h3,h4,_,_,_⟩ := attached_fan_component_with_cap hF hFc hO hOb hOF hOc hmeet hp hpN hatt
  exact ⟨C,h1,h2,h3,h4⟩

end GeneralMultibrot.CanonicalFullContinuum
