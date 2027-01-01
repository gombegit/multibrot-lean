/- Actual disk-coordinate nondegeneracy from a finite upper annular
height, and genuine radius comparison from lower/upper collar heights. -/
module
public import GeneralMultibrot.ActualPrimitiveInnerCollarTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnnularAnalyticLift
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.UnboundedChartDistortion
open GeneralMultibrot.ActualPrimitiveInnerCollarTransport
namespace GeneralMultibrot.ActualPrimitiveFrameRadialBounds
set_option maxHeartbeats 2500000

/-- A physical ring of height at most H cannot surround a continuum
which is entirely inside the normalized concentric radius
exp(-2*pi*(H+1)). No boundary extension of the disk is needed. -/
theorem actual_disk_inner_radius_lower {U K:Set ℂ}(hU:IsOpen U)(hK:IsCompact K)
    (hKU:K⊆U){a:ℂ}(ha:a∈K)(C:RingCoordinates U K)(D:DiskCoordinates U a)
    {H:ℝ}(hH:C.h≤H):
    ∃z∈K,Real.exp (-(2*Real.pi*(H+1)))<‖D.ψ z‖:=by
  by_contra! hAll
  let m:=H+1
  let r:=Real.exp (-(2*Real.pi*m))
  have hm:0<m:=by linarith [C.chart.af.h_pos]
  have hr:0<r:=Real.exp_pos _
  have hR: r*Real.exp (2*Real.pi*m)=1:=by dsimp [r];rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  let k:ℂ→ℂ:=fun w=>D.φ ((r:ℂ)*w)
  let E:ℂ→ℂ:=k∘annularExp
  let B:=ball (0:ℂ) (Real.exp (2*Real.pi*m))
  have hMap:MapsTo (fun w:ℂ=>(r:ℂ)*w) B (ball (0:ℂ) 1):=by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    calc _<r*Real.exp (2*Real.pi*m):=mul_lt_mul_of_pos_left hw hr
         _=1:=hR
  have hkd:DifferentiableOn ℂ k B:=D.φd.comp (by fun_prop) hMap
  have hki:InjOn k B:=by
    intro z hz w hw e
    exact mul_left_cancel₀ (by exact_mod_cast hr.ne') (D.φb.injOn (hMap hz) (hMap hw) e)
  have hB(z:ℂ)(hz:z∈verticalStrip m):annularExp z∈B:=
    mem_ball_zero_iff.2 (annularExp_maps hz).2
  have hEd:DifferentiableOn ℂ E (verticalStrip m):=
    hkd.comp (by unfold annularExp;fun_prop) (fun z hz=>hB z hz)
  have hEm:MapsTo E (verticalStrip m) (U\K):=by
    intro z hz
    have hD:=hMap (hB z hz)
    refine ⟨D.φb.mapsTo hD,?_⟩
    intro hx
    have hh:=hAll _ hx
    change ‖D.ψ (D.φ ((r:ℂ)*annularExp z))‖≤r at hh
    rw [D.right _ hD,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hh
    exact (not_lt_of_ge hh) (by simpa only [mul_one] using mul_lt_mul_of_pos_left (annularExp_maps hz).1 hr)
  have hEp:∀z∈verticalStrip m,E (z+I)=E z:=fun z _=>by simp only [E,Function.comp_apply,annularExp_period]
  have hEf:∀z∈verticalStrip m,∀w∈verticalStrip m,E z=E w→∃n:ℤ,w=z+(n:ℂ)*I:=by
    intro z hz w hw e
    exact annularExp_eq_imp_deck (hki (hB z hz) (hB w hw) e)
  let s:ℂ:=(m/2:ℝ)
  have hs:s∈verticalStrip m:=by constructor <;> simp [s] <;> linarith
  obtain ⟨L,hL⟩:=analytic_disk_winding (Real.exp_pos (2*Real.pi*m)) hkd hki hs le_rfl
  have hka:k 0=a:=by simp [k,D.φ0]
  have hW:AnnularMarking.WindingWitness (fun t:ℝ=>E (s+(t:ℂ)*I)) a 1 L:=by rw [←hka];exact hL
  obtain ⟨R,A,hSurj,hFib,hRW⟩:=C.vertical_view hU hK
  obtain ⟨T,Td,Ti,Tm,Te,Tp⟩:=actual_marked_annular_lift A hSurj hFib
    (fun z hz he=>(A.maps hz).2 (he.symm ▸ ha)) (hRW a ha) hEd hEm hEp hEf hs hW
  have hBound:=strip_degree_bound hm (show 0<(1:ℝ) by norm_num) Td Tm
    (fun z hz=>by simpa using Tp z hz 1)
  linarith

/-- Explicit uniform upper and lower radii of a connected compactum
inside normalized disk coordinates, from the true ring height
lying in a compact subinterval of (0,+infinity). -/
theorem actual_compactum_radius_interval {m H:ℝ}(hm:0<m)(hH:m≤H):
    ∃b C:ℝ,0<b∧0<C∧∀{U K:Set ℂ},IsOpen U→IsBounded U→IsCompact K→IsPreconnected K→
    K⊆U→∀{a:ℂ},a∈K→∀(A:RingCoordinates U K)(D:DiskCoordinates U a),
    m≤A.h→A.h≤H→
    (∃z∈K,b*‖deriv D.φ 0‖≤‖z-a‖)∧
    (∀z∈K,‖z-a‖≤C*‖deriv D.φ 0‖):=by
  let r:=Real.exp (-(2*Real.pi*(H+1)))
  let ρ:=1-Real.exp (-(2*Real.pi*(m⁻¹+1)+1))
  let C:=Real.exp (((1+ρ)/(1-ρ))*(1-Real.log (1/4:ℝ)))
  have hr:0<r:=Real.exp_pos _
  have hρ:0≤ρ:=by
    dsimp [ρ]
    have h:=Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity:0≤2*Real.pi*(m⁻¹+1)+1))
    linarith
  have hρ1:ρ<1:=by dsimp [ρ];linarith [Real.exp_pos (-(2*Real.pi*(m⁻¹+1)+1))]
  refine ⟨r/4,C,by positivity,Real.exp_pos _,?_⟩
  intro U K hU hUb hK hConn hKU a ha A D hLo hHi
  obtain ⟨x,hx,hxR⟩:=actual_disk_inner_radius_lower hU hK hKU ha A D hHi
  have hLower:=schlicht_difference_lower (D.φd.analyticOnNhd isOpen_ball) D.φb.injOn (D.ψb.mapsTo (hKU hx))
  rw [D.left _ (hKU hx),D.φ0] at hLower
  constructor
  · refine ⟨x,hx,?_⟩
    calc r/4*‖deriv D.φ 0‖=r*‖deriv D.φ 0‖/4:=by ring
         _≤‖D.ψ x‖*‖deriv D.φ 0‖/4:=div_le_div_of_nonneg_right
           (mul_le_mul_of_nonneg_right hxR.le (norm_nonneg _)) (by norm_num)
         _≤_:=hLower
  · intro z hz
    have hUpper:=schlicht_difference_upper (D.φd.analyticOnNhd isOpen_ball) D.φb.injOn
      hρ hρ1 (actual_disk_target_cutoff_from_ring_height hU hUb hK hConn hKU ha A D hm hLo z hz)
    rw [D.left _ (hKU hz),D.φ0] at hUpper
    exact hUpper.trans_eq (mul_comm _ _)

end GeneralMultibrot.ActualPrimitiveFrameRadialBounds
