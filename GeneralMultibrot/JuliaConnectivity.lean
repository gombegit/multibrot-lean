module

public import GeneralMultibrot.ParameterPotentialTopology
public import GeneralMultibrot.ExteriorCovering
public import GeneralMultibrot.DynamicalBoettcherGlobal
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-! Boundary connectivity from genuine positive equipotentials.
This purely topological part uses compactness of sublevel sets and
continuity, not any local connectivity assertion. -/

open Set Filter Topology Metric Complex

namespace GeneralMultibrot.JuliaConnectivity
set_option maxHeartbeats 1000000

/-- Every neighborhood of a boundary point of the zero level of a
nonnegative continuous potential meets all sufficiently low positive
levels. -/
theorem frontier_neighborhood_meets_levels {G : ℂ → ℝ} (hG : Continuous G)
    (hn : ∀ z,0≤G z) {x : ℂ} (hx : x ∈ frontier {z | G z=0})
    {V : Set ℂ} (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ η>0,∀ t ∈ Ioc 0 η, ∃ y∈V,G y=t := by
  have hZ : IsClosed {z | G z=0} := isClosed_eq hG continuous_const
  have hx0 : G x=0 := by
    have h := frontier_subset_closure hx
    rwa [hZ.closure_eq] at h
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds hxV)
  have hxc : x ∈ closure ({z | G z=0}ᶜ) := by
    rw [frontier_eq_closure_inter_closure] at hx
    exact hx.2
  obtain ⟨y,hyZ,hy⟩ := Metric.mem_closure_iff.1 hxc r hr
  have hyb : y∈ball x r := mem_ball.2 (by simpa [dist_comm] using hy)
  have hyp : 0<G y := lt_of_le_of_ne (hn y) (fun h => hyZ h.symm)
  refine ⟨G y,hyp,fun t ht => ?_⟩
  have hC : IsPreconnected (G '' ball x r) :=
    (convex_ball x r).isPreconnected.image G hG.continuousOn
  have h0 : 0∈G '' ball x r := ⟨x,mem_ball_self hr,hx0⟩
  have h1 : G y∈G '' ball x r := ⟨y,hyb,rfl⟩
  obtain ⟨z,hz,hzt⟩ := hC.ordConnected.out h0 h1 ⟨ht.1.le,ht.2⟩
  exact ⟨z,hball hz,hzt⟩

/-- The frontier of the zero set is preconnected if all positive level
sets are preconnected and sublevels are bounded. This proves connected
Julia boundaries from the actual Green chart, not just connected filled
sets. -/
theorem frontier_preconnected_of_levels {G : ℂ → ℝ} (hG : Continuous G)
    (hn : ∀ z,0≤G z) (hbd : ∀ t,Bornology.IsBounded {z | G z≤t})
    (hL : ∀ t>0,IsPreconnected {z | G z=t}) :
    IsPreconnected (frontier {z | G z=0}) := by
  let Z : Set ℂ := {z | G z=0}
  let J := frontier Z
  have hZ : IsClosed Z := isClosed_eq hG continuous_const
  have hJ : IsCompact J := (Metric.isCompact_of_isClosed_isBounded
    (isClosed_le hG continuous_const) (hbd 0)).of_isClosed_subset isClosed_frontier
    (fun z hz => by
      have hz0 : z∈Z := by rw [← hZ.closure_eq]; exact frontier_subset_closure hz
      exact le_of_eq hz0)
  apply isPreconnected_closed_iff.2
  intro A B hA hB hAB hA' hB'
  by_contra hnab
  have hdis : Disjoint (J ∩ A) (J ∩ B) := Set.disjoint_left.2
    fun z hzA hzB => hnab ⟨z,hzA.1,hzA.2,hzB.2⟩
  obtain ⟨V,W,hV,hW,hVA,hWB,hVW⟩ := SeparatedNhds.of_isCompact_isCompact
    (hJ.inter_right hA) (hJ.inter_right hB) hdis
  have hJVW : J ⊆ V ∪ W := fun z hz =>
    (hAB hz).elim (fun h=>Or.inl (hVA ⟨hz,h⟩)) (fun h=>Or.inr (hWB ⟨hz,h⟩))
  let C := ({z | G z≤1} ∩ closure Zᶜ) \ (V∪W)
  have hC : IsCompact C :=
    ((Metric.isCompact_of_isClosed_isBounded (isClosed_le hG continuous_const) (hbd 1)).inter_right
      isClosed_closure).diff (hV.union hW)
  have hCpos : ∀ z∈C,0<G z := by
    intro z hz
    apply lt_of_le_of_ne (hn z)
    intro he
    have hzJ : z∈J := by
      change z∈frontier Z
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure he.symm,hz.1.2⟩
    exact hz.2 (hJVW hzJ)
  obtain ⟨δ,hδ,hsub⟩ : ∃ δ>0, ∀ t ∈ Ioc 0 δ,{z | G z=t} ⊆ V∪W := by
    rcases C.eq_empty_or_nonempty with h0|hne
    · refine ⟨1,one_pos,fun t ht z hz => ?_⟩
      by_contra hout
      have hzC : z∈C := ⟨⟨hz.trans_le ht.2,subset_closure (fun hz0 => ht.1.ne' (hz.symm.trans hz0))⟩,hout⟩
      rw [h0] at hzC
      exact hzC
    · obtain ⟨z,hz,hmin⟩ := hC.exists_isMinOn hne hG.continuousOn
      have hpos := hCpos z hz
      refine ⟨min 1 (G z/2),lt_min one_pos (by linarith),fun t ht w hw => ?_⟩
      by_contra hout
      have hwC : w∈C := ⟨⟨hw.trans_le (ht.2.trans (min_le_left _ _)),
        subset_closure (fun hw0 => ht.1.ne' (hw.symm.trans hw0))⟩,hout⟩
      have h := hmin hwC
      change G z≤G w at h
      change G w=t at hw
      linarith [ht.2.trans (min_le_right _ _)]
  obtain ⟨x,hx,hxa⟩ := hA'
  obtain ⟨y,hy,hyb⟩ := hB'
  obtain ⟨η,hη,hηV⟩ := frontier_neighborhood_meets_levels hG hn hx hV (hVA ⟨hx,hxa⟩)
  obtain ⟨ξ,hξ,hξW⟩ := frontier_neighborhood_meets_levels hG hn hy hW (hWB ⟨hy,hyb⟩)
  let t := min δ (min η ξ)
  have ht : 0<t := lt_min hδ (lt_min hη hξ)
  have htδ : t≤δ := min_le_left _ _
  have htη : t≤η := (min_le_right _ _).trans (min_le_left _ _)
  have htξ : t≤ξ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨v,hvV,hvt⟩ := hηV t ⟨ht,htη⟩
  obtain ⟨w,hwW,hwt⟩ := hξW t ⟨ht,htξ⟩
  rcases (hL t ht).subset_or_subset hV hW hVW (hsub t ⟨ht,htδ⟩) with h|h
  · exact Set.disjoint_left.1 hVW (h hwt) hwW
  · exact Set.disjoint_left.1 hVW hvV (h hvt)


open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ExteriorCovering

/-- Every actual positive equipotential above the critical potential
is the continuous image of a genuine round circle, so is connected. -/
theorem greenLevel_connected_of_globalChart {d : ℕ} {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) (c : ℂ) {t : ℝ}
    (ht : greenPotential d c 0<t) :
    IsConnected {z | greenPotential d c z=t} := by
  let S := sphere (0:ℂ) (Real.exp t)
  have hm : MapsTo (fun w : ℂ => (c,w)) S (dynamicalRound d) := by
    intro w hw
    have he : ‖w‖=Real.exp t := by simpa [S,mem_sphere,dist_zero_right] using hw
    change Real.exp (greenPotential d c 0)<‖w‖
    rw [he]
    exact Real.exp_lt_exp.mpr ht
  have hC : IsConnected S := isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ (Real.exp_pos _).le
  have hcont := C.chi_cont.comp (continuous_const.prodMk continuous_id).continuousOn hm
  have him := hC.image (fun w : ℂ => χ (c,w)) hcont
  have heq : {z | greenPotential d c z=t} = (fun w : ℂ => χ (c,w)) '' S := by
    ext z
    constructor
    · intro hz
      change greenPotential d c z=t at hz
      have hzD : (c,z) ∈ dynamicalDomain d := by change greenPotential d c 0<greenPotential d c z; rwa [hz]
      have hw : φ (c,z)∈S := by
        rw [show S = sphere (0:ℂ) (Real.exp t) from rfl,mem_sphere,dist_zero_right,C.phi_norm _ hzD]
        exact congrArg Real.exp hz
      exact ⟨φ (c,z),hw,C.chi_phi _ hzD⟩
    · rintro ⟨w,hw,rfl⟩
      have hwR := hm hw
      have hzD := C.chi_maps (c,w) hwR
      have h1 := C.phi_norm (c,χ (c,w)) hzD
      rw [C.phi_chi _ hwR] at h1
      have h2 : ‖w‖ = Real.exp t := by simpa [S,mem_sphere,dist_zero_right] using hw
      exact Real.exp_injective (h1.symm.trans h2)
  rw [heq]
  exact him

/-- On any actual parameter in the Multibrot set, the global dynamical
chart implies connectedness of the filled Julia set and its frontier.
No local connectivity or rigidity assumption is included. -/
theorem connected_filled_and_julia_of_globalChart {d : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d) :
    IsConnected (filledJuliaSet d c) ∧ IsConnected (frontier (filledJuliaSet d c)) := by
  let G := greenPotential d c
  have hpair : Continuous (fun z : ℂ => (c,z)) := by fun_prop
  have hcomp := (continuous_greenPotential d hd).comp hpair
  have hG : Continuous G := hcomp
  have hn : ∀ z,0≤G z := greenPotential_nonneg d hd c
  have hbd : ∀ t,Bornology.IsBounded {z | G z≤t} := by
    intro t
    refine (isBounded_closedBall (x:=(0:ℂ)) (r:=Real.exp (t + Real.log (1+‖c‖)))).subset ?_
    exact greenSet_subset_closedBall hd c (I:=Iic t) fun s hs => hs
  have hc0 : G 0=0 := greenPotential_zero_of_mem hd hc
  have hL : ∀ t>0,IsPreconnected {z | G z=t} := by
    intro t ht
    exact (greenLevel_connected_of_globalChart C c (by change G 0<t; rwa [hc0])).isPreconnected
  have hZ : filledJuliaSet d c = {z | G z=0} := by
    ext z; exact mem_filledJuliaSet_iff_green hd
  have hN : (filledJuliaSet d c).Nonempty := ⟨0,(mem_filledJuliaSet_iff_green hd).2 hc0⟩
  have hproper : filledJuliaSet d c ≠ univ := by
    intro he
    have hb := (isCompact_filledJuliaSet hd c).isBounded
    rw [he] at hb
    exact NormedSpace.unbounded_univ ℂ ℂ hb
  refine ⟨⟨hN,?_⟩,⟨nonempty_frontier_iff.2 ⟨hN,hproper⟩,?_⟩⟩
  · rw [hZ]
    exact zeroSet_preconnected_of_levels hG hn hbd hL
  · rw [hZ]
    exact frontier_preconnected_of_levels hG hn hbd hL

end GeneralMultibrot.JuliaConnectivity
