/-
A genuine embedded fixed-height annular funnel supplies a lower bound
for the actual RingCoordinates modulus of its filled Jordan domain.
The orientation is checked from the actual ordinary exterior marking,
not inferred from an unlabeled annular covering. No LC of K assumed.
-/
module
public import GeneralMultibrot.ActualJordanRingHeight
public import GeneralMultibrot.ActualPrimitiveFixedHeightCollar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedUniversalCoverCore
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularMarking
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnnularAnalyticLift
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualPrimitiveFunnelRingHeight
set_option maxHeartbeats 2800000

/-- The marked embedding of the whole y-annulus around its compact
physical core gives an actual ring chart of height at least y. -/
theorem actual_funnel_ring_height {K Y D:Set ℂ}{φ θ P:ℂ→ℂ}{h y:ℝ}
    (hK:IsCompact K)(hConn:IsPreconnected K)(hFull:IsPreconnected Kᶜ)(hNon:K.Nontrivial)
    (hY:Y⊆Kᶜ)(E:ExteriorPair K φ θ)(U:UniversalEnd Y (𝓝ˢ K) θ P h)
    (hy:0<y)(hyh:y≤h)(hD:TauCeti.IsJordanDomain D)(hKD:K⊆D)
    (hEx:P '' S y=D\K)
    (hFib:∀z∈S y,∀w∈S y,P z=P w→∃n:ℤ,w=z+n):
    ∃ A:RingCoordinates D K,y≤A.h:=by
  obtain ⟨A⟩:=actual_ring_coordinates_exists hD.isOpen hD.isSimplyConnected hD.isBounded hK hConn hFull hNon hKD
  obtain ⟨Q,AQ,hQs,hQf,hQw⟩:=A.vertical_view hD.isOpen hK
  let R:ℂ→ℂ:=fun z=>P (I*z)
  have hRm:MapsTo R (verticalStrip y) (D\K):=fun z hz=>hEx ▸ mem_image_of_mem P (rotate_to_horizontal hz)
  have hRd:DifferentiableOn ℂ R (verticalStrip y):=
    U.af.diff.comp (by fun_prop) (fun z hz=>S_mono hyh (rotate_to_horizontal hz))
  have hRp:∀z∈verticalStrip y,R (z+I)=R z:=by
    intro z hz
    change P (I*(z+I))=P (I*z)
    rw [show I*(z+I)=I*z+(-1:ℤ) by push_cast;linear_combination I_sq]
    exact U.af.per (S_mono hyh (rotate_to_horizontal hz)) (-1)
  have hRf:∀z∈verticalStrip y,∀w∈verticalStrip y,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I:=by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=hFib _ (rotate_to_horizontal hz) _ (rotate_to_horizontal hw) he
    refine ⟨-n,?_⟩
    push_cast
    linear_combination (-I)*hn+(w-z)*I_sq
  obtain ⟨a,ha⟩:=hNon.nonempty
  obtain ⟨lam,hlam,hinf⟩:=E.phi_norm
  obtain ⟨M,Md,Me,Mp⟩:=exterior_log_increment E.phi_diff (fun z hz e=>E.phi_maps hz (e ▸ ha)) hlam hinf
  obtain ⟨l,ld,le,lp⟩:=U.log_mark
  have lm:MapsTo l (S h) half:=fun z hz=>by
    have e:=E.theta_maps (hY (U.af.maps hz))
    change 1<‖θ (P z)‖ at e
    rwa [←le _ hz,norm_exp,Real.one_lt_exp_iff] at e
  have hM:∀z∈S h,exp (M (l z))=P z-a:=fun z hz=>by
    rw [Me _ (lm hz),le _ hz,E.right _ (hY (U.af.maps hz))]
  let s:ℂ:=((y/2:ℝ):ℂ)
  have hs:s∈verticalStrip y:=by simp [s,verticalStrip,half_pos hy,half_lt_self hy]
  let L:ℝ→ℂ:=fun t=>M (l (I*(s+(t:ℂ)*I)))
  have hpath:∀t:ℝ,s+(t:ℂ)*I∈verticalStrip y:=fun t=>by simpa [verticalStrip,add_re,mul_re] using hs
  have hPathH:∀t:ℝ,I*(s+(t:ℂ)*I)∈S h:=fun t=>S_mono hyh (rotate_to_horizontal (hpath t))
  have hW:WindingWitness (fun t:ℝ=>R (s+(t:ℂ)*I)) a 1 L:=by
    refine ⟨?_,fun t ht=>hM _ (hPathH t),?_⟩
    · dsimp [L]
      exact (Md.continuousOn.comp ld.continuousOn lm).comp (by fun_prop) (fun t _=>hPathH t)
    · dsimp [L]
      simp only [ofReal_one,ofReal_zero,zero_mul,add_zero,one_mul,Nat.cast_one]
      have e:I*(s+I)=I*s+(-1:ℤ):=by push_cast;linear_combination I_sq
      have hsH: I*s∈S h:=S_mono hyh (rotate_to_horizontal hs)
      rw [e,log_period_int lp hsH]
      push_cast
      have hh:l (I*s)-(-1)*(2*π*I)=l (I*s)+2*π*I:=by ring
      rw [hh,Mp _ (lm hsH)]
  obtain ⟨T,Td,_,Tm,Te,Tper⟩:=actual_marked_annular_lift AQ hQs hQf
    (fun z hz he=>(AQ.maps hz).2 (he ▸ ha)) (hQw a ha) hRd hRm hRp hRf hs hW
  have hBound:=strip_degree_bound hy (show 0<(1:ℝ) by norm_num) Td Tm
    (by intro z hz;simpa only [Int.cast_one,ofReal_one,one_mul] using Tper z hz 1)
  exact ⟨A,by simpa only [one_mul] using hBound⟩

end GeneralMultibrot.ActualPrimitiveFunnelRingHeight
