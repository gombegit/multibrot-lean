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
namespace GeneralMultibrot.ActualPrimitiveShiftedRing
set_option maxHeartbeats 2800000

/-- A genuine embedded subcollar of the original physically marked
annular end, now separated from the entire larger compact inner core,
provides a lower bound on the true new ring modulus. The winding point
is original and lies in both cores; no analytic boundary of the larger
core is assumed. -/
theorem actual_shifted_funnel_ring_height {K K' Y D:Set ℂ}{φ θ P:ℂ→ℂ}{h a y:ℝ}
    (hKn:K.Nontrivial)(hY:Y⊆Kᶜ)(E:ExteriorPair K φ θ)
    (U:UniversalEnd Y (𝓝ˢ K) θ P h)
    (hK'c:IsCompact K')(hK'co:IsPreconnected K')(hK'f:IsPreconnected K'ᶜ)(hK'n:K'.Nontrivial)
    (hKK':K⊆K')(hK'D:K'⊆D)(hD:TauCeti.IsJordanDomain D)
    (ha:0≤a)(hy:0<y)(hyh:a+y≤h)
    (hEx:∀z∈S h,a<z.im→z.im<a+y→P z∈D\K')
    (hFib:∀z∈S h,∀w∈S h,a<z.im→z.im<a+y→a<w.im→w.im<a+y→P z=P w→∃n:ℤ,w=z+n):
    ∃ A:RingCoordinates D K',y≤A.h:=by
  obtain ⟨A⟩:=actual_ring_coordinates_exists hD.isOpen hD.isSimplyConnected hD.isBounded hK'c hK'co hK'f hK'n hK'D
  obtain ⟨Q,AQ,hQs,hQf,hQw⟩:=A.vertical_view hD.isOpen hK'c
  let rot:ℂ→ℂ:=fun z=>(a:ℂ)*I+I*z
  let R:ℂ→ℂ:=fun z=>P (rot z)
  have hrot(z:ℂ):(rot z).im=a+z.re:=by simp [rot,Complex.mul_im]
  have hBounds(z:ℂ)(hz:z∈verticalStrip y):rot z∈S h ∧ a<(rot z).im ∧ (rot z).im<a+y:=by
    have h0:0<z.re:=hz.1
    have h1:z.re<y:=hz.2
    rw [show rot z∈S h ↔ 0<(rot z).im ∧ (rot z).im<h from Iff.rfl,hrot]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have hRm:MapsTo R (verticalStrip y) (D\K'):=fun z hz=>hEx _ (hBounds z hz).1 (hBounds z hz).2.1 (hBounds z hz).2.2
  have hRd:DifferentiableOn ℂ R (verticalStrip y):=U.af.diff.comp (by unfold rot;fun_prop) (fun z hz=>(hBounds z hz).1)
  have hRp:∀z∈verticalStrip y,R (z+I)=R z:=by
    intro z hz
    change P (rot (z+I))=P (rot z)
    rw [show rot (z+I)=rot z+(-1:ℤ) by dsimp [rot];push_cast;linear_combination I_sq]
    exact U.af.per (hBounds z hz).1 (-1)
  have hRf:∀z∈verticalStrip y,∀w∈verticalStrip y,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I:=by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=hFib _ (hBounds z hz).1 _ (hBounds w hw).1
      (hBounds z hz).2.1 (hBounds z hz).2.2 (hBounds w hw).2.1 (hBounds w hw).2.2 he
    refine ⟨-n,?_⟩
    dsimp [rot] at hn
    push_cast
    linear_combination (-I)*hn+(w-z)*I_sq
  obtain ⟨b,hb⟩:=hKn.nonempty
  obtain ⟨lam,hlam,hinf⟩:=E.phi_norm
  obtain ⟨M,Md,Me,Mp⟩:=exterior_log_increment E.phi_diff (fun z hz e=>E.phi_maps hz (e ▸ hb)) hlam hinf
  obtain ⟨l,ld,le,lp⟩:=U.log_mark
  have lm:MapsTo l (S h) half:=fun z hz=>by
    have e:=E.theta_maps (hY (U.af.maps hz))
    change 1<‖θ (P z)‖ at e
    rwa [←le _ hz,norm_exp,Real.one_lt_exp_iff] at e
  have hM:∀z∈S h,exp (M (l z))=P z-b:=fun z hz=>by
    rw [Me _ (lm hz),le _ hz,E.right _ (hY (U.af.maps hz))]
  let s:ℂ:=((y/2:ℝ):ℂ)
  have hs:s∈verticalStrip y:=by simp [s,verticalStrip,half_pos hy,half_lt_self hy]
  let L:ℝ→ℂ:=fun t=>M (l (rot (s+(t:ℂ)*I)))
  have hpath:∀t:ℝ,s+(t:ℂ)*I∈verticalStrip y:=fun t=>by simpa [verticalStrip,add_re,mul_re] using hs
  have hPathH:∀t:ℝ,rot (s+(t:ℂ)*I)∈S h:=fun t=>(hBounds _ (hpath t)).1
  have hW:WindingWitness (fun t:ℝ=>R (s+(t:ℂ)*I)) b 1 L:=by
    refine ⟨?_,fun t ht=>hM _ (hPathH t),?_⟩
    · dsimp [L,rot]
      exact (Md.continuousOn.comp ld.continuousOn lm).comp (by fun_prop) (fun t _=>hPathH t)
    · dsimp [L]
      simp only [ofReal_one,ofReal_zero,zero_mul,add_zero,one_mul,Nat.cast_one]
      have e:rot (s+I)=rot s+(-1:ℤ):=by dsimp [rot];push_cast;linear_combination I_sq
      have hsH:rot s∈S h:=(hBounds s hs).1
      rw [e,log_period_int lp hsH]
      push_cast
      have hh:l (rot s)-(-1)*(2*π*I)=l (rot s)+2*π*I:=by ring
      rw [hh,Mp _ (lm hsH)]
  have hb':b∈K':=hKK' hb
  obtain ⟨T,Td,_,Tm,Te,Tper⟩:=actual_marked_annular_lift AQ hQs hQf
    (fun z hz he=>(AQ.maps hz).2 (he ▸ hb')) (hQw b hb') hRd hRm hRp hRf hs hW
  have hBound:=strip_degree_bound hy (show 0<(1:ℝ) by norm_num) Td Tm
    (by intro z hz;simpa only [Int.cast_one,ofReal_one,one_mul] using Tper z hz 1)
  exact ⟨A,by simpa only [one_mul] using hBound⟩

end GeneralMultibrot.ActualPrimitiveShiftedRing
