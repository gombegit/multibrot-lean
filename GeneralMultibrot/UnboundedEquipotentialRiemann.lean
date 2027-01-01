/- Actual equipotential sublevel Riemann domains in every unicritical
degree. Uses the true global dynamical Böttcher chart and connected
filled Julia set only, not MLC or any delay estimate. -/
module
public import GeneralMultibrot.ActualJuliaConnectivity
public import GeneralMultibrot.ActualReturnDiskNormalForm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ExteriorCovering GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.JuliaConnectivity
namespace GeneralMultibrot.UnboundedEquipotentialRiemann
set_option maxHeartbeats 2000000

/-- A connected positive radial interval gives a connected planar
round annulus (including unbounded or closed variants). -/
theorem connected_norm_preimage {J:Set ℝ} (hJ:IsConnected J) (hPos:∀r∈J,0<r):
    IsConnected {w:ℂ|‖w‖∈J}:=by
  let S:=sphere (0:ℂ) 1
  have hS:IsConnected S:=isConnected_sphere (by rw [Complex.rank_real_complex];norm_num) _ zero_le_one
  let f : ℝ × ℂ → ℂ :=fun p=>(p.1:ℂ)*p.2
  have hfc:Continuous f:=by dsimp [f];fun_prop
  have hEq:{w:ℂ|‖w‖∈J}=f '' (J×ˢS):=by
    ext w
    constructor
    · intro hw
      have h0:0<‖w‖:=hPos _ hw
      have hne:(‖w‖:ℂ)≠0:=by exact_mod_cast h0.ne'
      refine ⟨(‖w‖,w/(‖w‖:ℂ)),⟨hw,?_⟩,?_⟩
      · dsimp [S];rw [mem_sphere,dist_zero_right,norm_div,norm_real,Real.norm_of_nonneg h0.le,div_self h0.ne']
      · dsimp [f];field_simp
    · rintro ⟨⟨r,u⟩,⟨hr,hu⟩,rfl⟩
      have huN:‖u‖=1:=by simpa [S,mem_sphere,dist_zero_right] using hu
      change ‖(r:ℂ)*u‖∈J
      rw [norm_mul,norm_real,Real.norm_of_nonneg (hPos r hr).le,huN,mul_one]
      exact hr
  rw [hEq]
  exact (hJ.prod hS).image _ hfc.continuousOn

/-- All connected intervals of positive Green height describe true
connected bands through the actual round Böttcher chart. -/
theorem connected_positive_green_interval {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {J:Set ℝ} (hJ:IsConnected J) (hPos:∀t∈J,0<t):
    IsConnected {z:ℂ|greenPotential d c z∈J}:=by
  let C:=globalChart d hd
  let R:=Real.exp '' J
  let S:={w:ℂ|‖w‖∈R}
  have hR:IsConnected R:=hJ.image _ Real.continuous_exp.continuousOn
  have hRpos:∀r∈R,0<r:=by rintro _ ⟨t,ht,rfl⟩;exact Real.exp_pos _
  have hS:IsConnected S:=connected_norm_preimage hR hRpos
  have hc0:greenPotential d c 0=0:=greenPotential_zero_of_mem hd hc
  have hm:MapsTo (fun w:ℂ=>(c,w)) S (dynamicalRound d):=by
    intro w hw
    obtain ⟨t,ht,he⟩:=hw
    change Real.exp (greenPotential d c 0)<‖w‖
    rw [hc0,←he,Real.exp_zero]
    exact Real.one_lt_exp_iff.mpr (hPos _ ht)
  have hcont:=C.chi_cont.comp (continuous_const.prodMk continuous_id).continuousOn hm
  have heq:{z:ℂ|greenPotential d c z∈J}=(fun w:ℂ=>globalChi d hd c w) '' S:=by
    ext z
    constructor
    · intro hz
      have hzD:(c,z)∈dynamicalDomain d:=by change greenPotential d c 0<greenPotential d c z;rw [hc0];exact hPos _ hz
      refine ⟨globalPhi d hd c z,?_,C.chi_phi _ hzD⟩
      change ‖globalPhi d hd c z‖∈Real.exp '' J
      exact ⟨greenPotential d c z,hz,(C.phi_norm _ hzD).symm⟩
    · rintro ⟨w,hw,rfl⟩
      have hmw:=hm hw
      obtain ⟨t,ht,he⟩:=hw
      have hzD:=C.chi_maps (c,w) hmw
      have hh:=C.phi_norm (c,globalChi d hd c w) hzD
      rw [C.phi_chi _ hmw] at hh
      have heq:=Real.exp_injective (hh.symm.trans he.symm)
      change greenPotential d c (globalChi d hd c w)∈J
      rwa [heq]
  rw [heq]
  exact hS.image _ hcont

/-- Full and preconnected actual equipotential interior. -/
theorem actual_green_sublevel_properties {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d) {t:ℝ} (ht:0<t):
    IsOpen {z:ℂ|greenPotential d c z<t} ∧
    IsSimplyConnected {z:ℂ|greenPotential d c z<t} ∧
    Bornology.IsBounded {z:ℂ|greenPotential d c z<t}:=by
  let K:=filledJuliaSet d c
  let G:=greenPotential d c
  let B:={z:ℂ|G z∈Ioo 0 t}
  let U:={z:ℂ|G z<t}
  have hG:Continuous G:=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hG0:∀z,0≤G z:=greenPotential_nonneg d hd c
  have hKc: IsConnected K:=(connected_filledJulia_and_boundary hd hc).1
  have hB:IsConnected B:=connected_positive_green_interval hd hc (isConnected_Ioo ht) (fun r hr=>hr.1)
  have hUo:IsOpen U:=isOpen_lt hG continuous_const
  have hUb:Bornology.IsBounded U:=by
    apply (isBounded_closedBall (x:=(0:ℂ)) (r:=Real.exp (t+Real.log (1+‖c‖)))).subset
    exact greenSet_subset_closedBall hd c (I:=Iio t) fun s hs=>hs.le
  have hUc:Uᶜ={z:ℂ|G z∈Ici t}:=by ext z;simp [U,not_lt]
  have hUf:IsPreconnected Uᶜ:=hUc.symm ▸ (connected_positive_green_interval hd hc isConnected_Ici (fun r hr=>ht.trans_le hr)).isPreconnected
  have hEq:K={z:ℂ|G z=0}:=by ext z;exact mem_filledJuliaSet_iff_green hd
  have hUn:U.Nonempty:=⟨0,by change greenPotential d c 0<t;rw [greenPotential_zero_of_mem hd hc];exact ht⟩
  have hUeq:U=K∪B:=by
    ext z
    change G z<t↔z∈K∨G z∈Ioo 0 t
    rw [hEq]
    change G z<t↔G z=0∨(0<G z∧G z<t)
    constructor
    · intro hz;rcases eq_or_lt_of_le (hG0 z) with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h,hz⟩
    · rintro (h | h)
      · rw [h];exact ht
      · exact h.2
  have hJne:(frontier K).Nonempty:=(connected_filledJulia_and_boundary hd hc).2.nonempty
  obtain ⟨x,hx⟩:=hJne
  have hxK:x∈K:=by
    change x∈filledJuliaSet d c
    rw [←(isClosed_filledJuliaSet hd c).closure_eq]
    exact frontier_subset_closure hx
  have hxU:x∈U:=by
    change G x<t
    rw [show G x=0 from greenPotential_zero_of_mem_filled hd hxK]
    exact ht
  have hxC:x∈closure Kᶜ:=by
    have hh: x∈frontier Kᶜ:=by rwa [frontier_compl]
    exact frontier_subset_closure hh
  have hxB:x∈closure B:=by
    apply Metric.mem_closure_iff.2
    intro ε hε
    obtain ⟨z,hz,hzK⟩:=mem_closure_iff_nhds.1 hxC (ball x ε∩U)
      (inter_mem (ball_mem_nhds x hε) (hUo.mem_nhds hxU))
    have hGz:0<G z:=lt_of_le_of_ne (hG0 z) (fun he=>hzK ((mem_filledJuliaSet_iff_green hd).2 he.symm))
    exact ⟨z,⟨hGz,hz.2⟩,by simpa [dist_comm] using hz.1⟩
  have hB':IsPreconnected (insert x B):=hB.isPreconnected.subset_closure (subset_insert x B)
    (by exact insert_subset hxB subset_closure)
  have hKU:IsPreconnected (K∪insert x B):=hKc.isPreconnected.union x hxK (mem_insert _ _) hB'
  have he:K∪insert x B=K∪B:=by
    ext z;simp only [mem_union,mem_insert_iff]
    constructor
    · rintro (h | (rfl | h));exact Or.inl h;exact Or.inl hxK;exact Or.inr h
    · rintro (h | h);exact Or.inl h;exact Or.inr (Or.inr h)
  rw [he,←hUeq] at hKU
  exact ⟨hUo,actual_full_target_simplyConnected hUo hKU hUb hUf hUn,hUb⟩

/-- True normalized Riemann coordinates at any point in the actual
positive equipotential interior. -/
theorem actual_equipotential_disk_coordinates {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {t:ℝ} (ht:0<t) {z:ℂ} (hz:greenPotential d c z<t):
    Nonempty (DiskCoordinates {z:ℂ|greenPotential d c z<t} z):=by
  obtain ⟨hO,hSC,hB⟩:=actual_green_sublevel_properties hd hc ht
  exact actual_disk_coordinates hO hSC hB hz

end GeneralMultibrot.UnboundedEquipotentialRiemann
