/-  Same-bush accesses with identical physical low route have
only the two genuinely exterior high connectors as w.
No cancellation of divider-tail loops or independently chosen
native shifts is made. -/
module
public import GeneralMultibrot.ActualB13ReferenceArmTransport
public import GeneralMultibrot.ActualB13BranchedMetricOmegaReference
public import GeneralMultibrot.ActualB13HighBlockCompression
@[expose] public section
noncomputable section
open Filter hiding join
open Set Topology Metric Function
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 3500000

theorem actual_shared_low_route_w_class
    {O:Set ℂ}{p q x z:ℂ}{h k low ω ω':ℝ→ℂ}
    (H:FullPath O p x h)(K:FullPath O q x k)(L:FullPath O x z low)
    (hΩ:Lnd O ω (join h low))(hΩ':Lnd O ω' (join k low)):
    Lnd O (join ω (reversePath ω')) (join h (reversePath k)):=by
  have hw:ω' 1∈O:=hΩ'.ends.2.symm ▸ (K.cat L).2.1 oI
  have hRev:=hΩ'.reverse hw
  have hA:=hΩ.cat hRev (by
    have hE:=hΩ.ends.2
    have hE':=hΩ'.ends.2
    rw[join_one,L.2.2.2] at hE hE'
    rw[reversePath]
    have H:1-(0:ℝ)=1:=by ring
    rw[H]
    exact hE.trans hE'.symm)
  rw[actual_reverse_join_eq (K.2.2.2.trans L.2.2.1.symm)] at hA
  have hB:=actual_landed_concat_assoc H L (L.reverse.cat K.reverse).asLanded
  have hC:=actual_reference_arm_cancel L K.reverse.asLanded
  have hD:=H.refl_class.cat hC (by rw[join_zero];exact H.2.2.2.trans L.2.2.1.symm)
  exact hA.trans (hB.trans hD)

theorem actual_exterior_shared_low_w_transport
    {d N:ℕ}(hd:2≤d){a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {δ:ℝ}(hδ:0<δ)(p q r:ℝ×ℝ)(hp:δ≤p.1)(hq:δ≤q.1)(hr:δ≤r.1)
    (F:ℂ≃ₜℂ)
    (hF:MapsTo F (finitePostcritical d a N)ᶜ (finitePostcritical d b N)ᶜ)
    (hOuter:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    {z z':ℂ}{low low' ω ω' ωb ωb':ℝ→ℂ}
    (L:FullPath (positivePostcritical d a)ᶜ (directPhysicalStrip hd a r) z low)
    (L':FullPath (positivePostcritical d b)ᶜ (directPhysicalStrip hd b r) z' low')
    (hω:Lnd (positivePostcritical d a)ᶜ ω
      (join (actualDirectHighAccessBridge hd a p.2 r.2 p.1 r.1) low))
    (hω':Lnd (positivePostcritical d a)ᶜ ω'
      (join (actualDirectHighAccessBridge hd a q.2 r.2 q.1 r.1) low))
    (hωb:Lnd (positivePostcritical d b)ᶜ ωb
      (join (actualDirectHighAccessBridge hd b p.2 r.2 p.1 r.1) low'))
    (hωb':Lnd (positivePostcritical d b)ᶜ ωb'
      (join (actualDirectHighAccessBridge hd b q.2 r.2 q.1 r.1) low')):
    let wa:=join (actualDirectHighAccessBridge hd a p.2 r.2 p.1 r.1)
      (reversePath (actualDirectHighAccessBridge hd a q.2 r.2 q.1 r.1))
    let wb:=join (actualDirectHighAccessBridge hd b p.2 r.2 p.1 r.1)
      (reversePath (actualDirectHighAccessBridge hd b q.2 r.2 q.1 r.1))
    Lnd (positivePostcritical d a)ᶜ (join ω (reversePath ω')) wa∧
      Lnd (positivePostcritical d b)ᶜ (join ωb (reversePath ωb')) wb∧
      Lnd (finitePostcritical d b N)ᶜ (F∘wa) wb:=by
  intro wa wb
  have hA:=actual_shared_low_route_w_class
      ((actual_high_join_path hd ha hδ hp hr).mono inter_subset_right)
      ((actual_high_join_path hd ha hδ hq hr).mono inter_subset_right) L hω hω'
  have hB:=actual_shared_low_route_w_class
      ((actual_high_join_path hd hb hδ hp hr).mono inter_subset_right)
      ((actual_high_join_path hd hb hδ hq hr).mono inter_subset_right) L' hωb hωb'
  have hQ(u:ℝ×ℝ)(hu:δ≤u.1):EqOn
      (F∘actualDirectHighAccessBridge hd a u.2 r.2 u.1 r.1)
      (actualDirectHighAccessBridge hd b u.2 r.2 u.1 r.1) I₁:=by
    intro t ht
    change F (directPhysicalStrip hd a ((1-t)*u.1+t*r.1,(1-t)*u.2+t*r.2))=_
    apply hOuter
    nlinarith[mul_le_mul_of_nonneg_left hu (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left hr ht.1]
  have hExact:EqOn (F∘wa) wb I₁:=by
    intro t ht
    dsimp[wa,wb,join,Function.comp_apply]
    by_cases h:t≤1/2
    · rw[if_pos h,if_pos h]
      exact hQ p hp ⟨by linarith[ht.1],by linarith⟩
    · rw[if_neg h,if_neg h]
      dsimp[reversePath]
      exact hQ q hq ⟨by linarith[ht.2],by linarith[not_le.1 h]⟩
  have hWb:FullPath (finitePostcritical d b N)ᶜ (directPhysicalStrip hd b p) (directPhysicalStrip hd b q) wb:=by
    have H:=((actual_high_join_path hd hb hδ hp hr).mono inter_subset_right).cat
      (((actual_high_join_path hd hb hδ hq hr).mono inter_subset_right).reverse)
    exact H.mono (compl_subset_compl.2 (finitePostcritical_subset_positive d b N))
  exact ⟨hA,hB,hWb.refl_class.congr hExact.symm (fun _ _=>rfl)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
