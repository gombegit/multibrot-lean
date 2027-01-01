/- True GR level zero: the whole ordinary dynamical Green annulus
0<G<1 is an essential winding-one collar around any nonempty
marked full compact subcontinuum of the filled Julia. This gives
the exact base 2π independently of period and denominator. -/
module
public import GeneralMultibrot.ActualGRPeripheralHeightInclusion
public import GeneralMultibrot.ActualCanonicalExteriorPair
public import GeneralMultibrot.UnboundedEquipotentialRiemann
public import GeneralMultibrot.SatelliteActualAdmissibleRetraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ENNReal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualGRPeripheralHeightInclusion
open GeneralMultibrot.ActualCanonicalExteriorPair GeneralMultibrot.ExteriorWinding
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualAnnularAnalyticLift
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.SatelliteActualAdmissibleRetraction
namespace GeneralMultibrot.ActualGRBasePeripheralWidth
set_option maxHeartbeats 1800000

theorem actual_initial_peripheral_height {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K:Set ℂ}(hK:IsCompact K)(hKn:K.Nonempty)(hKF:K⊆filledJuliaSet d c)
    {φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair K φ θ)
    (B:UniversalEnd ({z|greenPotential d c z<1}\K) (𝓝ˢ K) θ P h):
    1/(2*Real.pi)≤h:=by
  let U:Set ℂ:={z|greenPotential d c z<1}
  obtain ⟨hU,hUs,hUb⟩:=actual_green_sublevel_properties hd hc (show (0:ℝ)<1 by norm_num)
  have hKU:K⊆U:=by
    intro z hz
    change greenPotential d c z<1
    rw [greenPotential_zero_of_mem_filled hd (hKF hz)]
    norm_num
  obtain ⟨C,hC⟩:=actual_one_hole_height_le_peripheral E B hK hKn hU hUs hUb hKU subset_rfl
  obtain ⟨R,AR,hRs,hRf,hRw⟩:=C.vertical_view hU hK
  obtain ⟨a,ha⟩:=hKn
  let m:ℝ:=1/(2*Real.pi)
  have hm:0<m:=by dsimp[m];positivity
  have hmE:2*Real.pi*m=1:=by
    dsimp[m];field_simp[Real.pi_ne_zero]
  let G:=actual_global_exterior_pair hd hc
  let F:ℂ→ℂ:=fun z=>globalChi d hd c (annularExp z)
  have hExp:MapsTo annularExp (verticalStrip m) exterior:=fun z hz=>(annularExp_maps hz).1
  have hFd:DifferentiableOn ℂ F (verticalStrip m):=G.phi_diff.comp
    (fun z _=>(annularExp_deriv z).differentiableAt.differentiableWithinAt) hExp
  have hFm:MapsTo F (verticalStrip m) (U\K):=by
    intro z hz
    have hNorm:= (annularExp_maps hz).2
    rw [hmE] at hNorm
    refine ⟨?_,fun h=>G.phi_maps (hExp hz) (hKF h)⟩
    change greenPotential d c (globalChi d hd c (annularExp z))<1
    rw [actual_green_exterior_log hd hc _ (hExp hz)]
    exact (Real.log_lt_iff_lt_exp (zero_lt_one.trans (hExp hz))).2 hNorm
  have hFp:∀z∈verticalStrip m,F (z+I)=F z:=by
    intro z hz
    dsimp[F]
    rw [annularExp_period]
  have hFf:∀z∈verticalStrip m,∀w∈verticalStrip m,F z=F w→∃n:ℤ,w=z+(n:ℂ)*I:=by
    intro z hz w hw he
    have ee:=congrArg (globalPhi d hd c) he
    change globalPhi d hd c (globalChi d hd c (annularExp z))=
      globalPhi d hd c (globalChi d hd c (annularExp w)) at ee
    rw [G.left _ (hExp hz),G.left _ (hExp hw)] at ee
    exact annularExp_eq_imp_deck ee
  let s:ℂ:=((m/2:ℝ):ℂ)
  have hs:s∈verticalStrip m:=by
    change 0<m/2∧m/2<m
    exact ⟨half_pos hm,half_lt_self hm⟩
  obtain ⟨lam,hlam,hInf⟩:=G.phi_norm
  obtain ⟨L,hL⟩:=exterior_winding_from_normalization G.phi_diff
    (fun z hz hza=>G.phi_maps hz (hza ▸ hKF ha)) hlam hInf hs.1
  obtain ⟨T,Td,Ti,Tm,hT,hTp⟩:=actual_marked_annular_lift AR hRs hRf
    (fun z hz h=> (AR.maps hz).2 (h ▸ ha)) (hRw a ha) hFd hFm hFp hFf hs hL
  have hHeight:=strip_degree_bound hm (show 0<(1:ℝ) by norm_num) Td Tm
    (by intro z hz;simpa only [Int.cast_one,Complex.ofReal_one,one_mul] using hTp z hz 1)
  exact (by simpa [m] using hHeight : 1/(2*Real.pi)≤C.h).trans hC

theorem actual_initial_peripheral_width {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K:Set ℂ}(hK:IsCompact K)(hKn:K.Nonempty)(hKF:K⊆filledJuliaSet d c)
    {φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair K φ θ)
    (B:UniversalEnd ({z|greenPotential d c z<1}\K) (𝓝ˢ K) θ P h):
    (ENNReal.ofReal h)⁻¹≤ENNReal.ofReal (2*Real.pi):=by
  have he:=actual_initial_peripheral_height hd hc hK hKn hKF E B
  have h':(ENNReal.ofReal h)⁻¹≤(ENNReal.ofReal (1/(2*Real.pi)))⁻¹:=
    ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal he)
  simpa only [one_div,ENNReal.ofReal_inv_of_pos (show 0<2*Real.pi by positivity),inv_inv] using h'
end GeneralMultibrot.ActualGRBasePeripheralWidth
