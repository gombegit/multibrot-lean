/-
Actual marked annular width comparison for arbitrary physical
inclusions of Jordan rings carrying the same positive winding
about a marked point. In particular both outer and inner domain
monotonicity follow without an assumed extremal metric law.
-/
module
public import GeneralMultibrot.ActualJordanRingHeight

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal (AF)
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.AnnularMarking (WindingWitness strip_add_int_deck)
open GeneralMultibrot.ActualAnnularAnalyticLift
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualAnnularMarkedInclusion
set_option maxHeartbeats 5000000

/-- Actual winding of the *specified* normalized vertical rotation
of a canonical one-hole universal strip. -/
theorem explicit_canonical_vertical_winding {U K:Set ℂ} (A:RingCoordinates U K)
    {a:ℂ} (ha:a∈K) {s:ℂ} (hs:s∈verticalStrip A.h):
    ∃L,WindingWitness (fun t:ℝ=>A.P (Complex.I*(s+(t:ℂ)*Complex.I))) a 1 L:=by
  let h:=A.h
  let E:=A.exteriorPair
  let P:=A.P
  let B:=A.chart.af
  obtain ⟨lam,hlam,hinf⟩:=E.phi_norm
  obtain ⟨M,Md,Me,Mp⟩:=exterior_log_increment E.phi_diff (fun z hz e=>E.phi_maps hz (e ▸ ha)) hlam hinf
  obtain ⟨l,ld,le,lp⟩:=A.chart.log_mark
  have lm:MapsTo l (S h) half:=fun z hz=>by
    have e:=E.theta_maps (B.maps hz).2
    change 1<‖A.theta (P z)‖ at e
    rwa [←le _ hz,norm_exp,Real.one_lt_exp_iff] at e
  have hM:∀z∈S h,exp (M (l z))=P z-a:=fun z hz=>by
    rw [Me _ (lm hz),le _ hz,E.right _ (B.maps hz).2]
  let L:ℝ→ℂ:=fun t=>M (l (Complex.I*(s+(t:ℂ)*Complex.I)))
  have hpath:∀t:ℝ,s+(t:ℂ)*Complex.I∈verticalStrip h:=fun t=>by simpa [verticalStrip,add_re,mul_re] using hs
  refine ⟨L,?_,fun t ht=>hM _ (rotate_to_horizontal (hpath t)),?_⟩
  · dsimp [L]
    exact (Md.continuousOn.comp ld.continuousOn lm).comp (by fun_prop) (fun t _=>rotate_to_horizontal (hpath t))
  · dsimp [L]
    simp only [ofReal_one,ofReal_zero,zero_mul,add_zero,one_mul,Nat.cast_one]
    have e:Complex.I*(s+Complex.I)=Complex.I*s+(-1:ℤ):=by push_cast;linear_combination I_sq
    rw [e,log_period_int lp (rotate_to_horizontal hs)]
    push_cast
    have hh:l (Complex.I*s)-(-1)*(2*π*Complex.I)=l (Complex.I*s)+2*π*Complex.I:=by ring
    rw [hh,Mp _ (lm (rotate_to_horizontal hs))]

theorem actual_marked_annular_inclusion_height {h k:ℝ} {X Y:Set ℂ} {P Q:ℂ→ℂ}
    (A:AnnularStripCover h X P) (B:AnnularStripCover k Y Q) (hXY:X⊆Y)
    (hPf:∀z∈verticalStrip h,∀w∈verticalStrip h,P z=P w→∃n:ℤ,w=z+(n:ℂ)*Complex.I)
    (hQs:∀y∈Y,∃z∈verticalStrip k,Q z=y)
    (hQf:∀z∈verticalStrip k,∀w∈verticalStrip k,Q z=Q w→∃n:ℤ,w=z+(n:ℂ)*Complex.I)
    {a:ℂ} (ha:a∉Y)
    (hPw:∀z∈verticalStrip h,∃L,WindingWitness (fun t:ℝ=>P (z+(t:ℂ)*Complex.I)) a 1 L)
    (hQw:∀z∈verticalStrip k,∃L,WindingWitness (fun t:ℝ=>Q (z+(t:ℂ)*Complex.I)) a 1 L):
    h≤k:=by
  let s:ℂ:=((h/2:ℝ):ℂ)
  have hs:s∈verticalStrip h:=by
    change 0<h/2∧h/2<h
    constructor <;> linarith [A.pos]
  obtain ⟨L,hL⟩:=hPw s hs
  obtain ⟨T,Td,_,Tm,_,Tp⟩:=actual_marked_annular_lift B hQs hQf
    (fun z hz he=>ha (by rw [←he];exact B.maps hz)) hQw A.holo (A.maps.mono_right hXY) A.period hPf hs hL
  have hBound:=strip_degree_bound A.pos (show 0<(1:ℝ) by norm_num) Td Tm
    (by intro z hz;simpa only [Int.cast_one,ofReal_one,one_mul] using Tp z hz 1)
  simpa only [one_mul] using hBound

/-- Monotonicity for any two actual canonical rings lying one
inside the other, with a point common to their inner holes. -/
theorem actual_marked_ring_inclusion_height {U U' K K':Set ℂ}
    (A:RingCoordinates U K) (B:RingCoordinates U' K')
    (hU:IsOpen U) (hU':IsOpen U') (hK:IsCompact K) (hK':IsCompact K')
    (hInc:U\K⊆U'\K') {a:ℂ} (ha:a∈K) (ha':a∈K'):
    A.h≤B.h:=by
  obtain ⟨P,AP,hPs,hPf,hPw⟩:=A.vertical_view hU hK
  obtain ⟨Q,AQ,hQs,hQf,hQw⟩:=B.vertical_view hU' hK'
  exact actual_marked_annular_inclusion_height AP AQ hInc hPf hQs hQf
    (fun h=>h.2 ha') (hPw a ha) (hQw a ha')

theorem actual_jordan_ring_inner_mono {U K K':Set ℂ} (hU:TauCeti.IsJordanDomain U)
    (hK:TauCeti.IsJordanDomain K) (hK':TauCeti.IsJordanDomain K')
    (hn:closure K⊆U) (hn':closure K'⊆U) (hSub:closure K⊆closure K'):
    jordanRingHeight hU hK' hn'≤jordanRingHeight hU hK hn:=by
  obtain ⟨a,ha⟩:=hK.nonempty
  exact actual_marked_ring_inclusion_height
    (Classical.choice (actual_jordan_ring_coordinates_exists hU hK' hn'))
    (Classical.choice (actual_jordan_ring_coordinates_exists hU hK hn))
    hU.isOpen hU.isOpen hK'.isCompact_closure hK.isCompact_closure
    (fun z hz=>⟨hz.1,fun hzK=>hz.2 (hSub hzK)⟩) (hSub (subset_closure ha)) (subset_closure ha)

end GeneralMultibrot.ActualAnnularMarkedInclusion
