/- Nonzero winding of one *actual original source* small loop passes
through the genuine marking homeomorphism and any actual free loop
homotopy. The terminal loop is noncontractible even in the coarser
exterior, not merely in the finer exterior. -/
module
public import GeneralMultibrot.ActualPrimitiveSmallPeripheralLoop
@[expose] public section
noncomputable section
open Set Topology Function Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.AnnularMarking (WindingWitness)
open GeneralMultibrot.ActualPrimitivePeripheralLoopLift
open GeneralMultibrot.ActualPrimitiveSmallPeripheralLoop
namespace GeneralMultibrot.ActualPrimitivePeripheralEssentialTerminal
set_option maxHeartbeats 1800000
local notation "I₀"=>unitInterval

theorem actual_essential_terminal {Y Z:Set ℂ}{a b l:C(I₀,ℂ)}
    (H:LoopHom Y a b){F:ℂ→ℂ}(hF:ContinuousOn F Y)(hMap:MapsTo F Y Z)
    (hL:∀t,l t=F (a t)){q:ℂ}(hq:q∉Z){L:ℝ→ℂ}
    (hW:WindingWitness (extI l) q 1 L):¬ConstLoop Y b:=by
  intro hCon
  have hH:=H
  obtain ⟨Q,hQ,h0,h1,hLoop⟩:=hH
  have hb(t:I₀):b t∈Y:=h1 t ▸ hQ (1,t)
  let b':C(I₀,ℂ):=⟨F ∘ b,hF.comp_continuous b.continuous hb⟩
  have H':LoopHom Z l b':=actual_loopHom_map H hF hMap hL (fun _=>rfl)
  obtain ⟨x,Hx⟩:=hCon
  have Hx':LoopHom Z b' (ContinuousMap.const I₀ (F x)):=
    actual_loopHom_map Hx hF hMap (fun _=>rfl) (fun _=>rfl)
  have h1:=actual_wind_of_loopHom H' hq
  have h2:=actual_wind_of_loopHom Hx' hq
  have hx:F x≠q:=by
    obtain ⟨R,hR,_,hEnd,_⟩:=Hx'
    intro he
    apply hq
    rw [←he]
    have hr:=hR (1,0)
    rw [hEnd 0] at hr
    exact hr
  have hwA:=wind_eq hW.cont hW.log_eq
  have hwB:=wind_eq (J:=extI (ContinuousMap.const I₀ (F x))) (q:=q)
    (L:=fun _=>log (F x-q)) continuousOn_const
    (by intro t ht;change exp (log (F x-q))=F x-q;exact exp_log (sub_ne_zero.mpr hx))
  rw [hW.delta] at hwA
  simp only [Nat.cast_one,one_mul,add_sub_cancel_left] at hwA
  rw [show log (F x-q)-log (F x-q)=0 from sub_self _] at hwB
  rw [h1,h2,←hwB] at hwA
  exact two_pi_I_ne_zero hwA

/-- No additional source homotopy is needed to prove the initial
loop essential. -/
theorem actual_essential_initial {Y Z:Set ℂ}{a l:C(I₀,ℂ)}
    (ha:∀t,a t∈Y)(hClosed:a 1=a 0){F:ℂ→ℂ}(hF:ContinuousOn F Y)(hMap:MapsTo F Y Z)
    (hL:∀t,l t=F (a t)){q:ℂ}(hq:q∉Z){L:ℝ→ℂ}
    (hW:WindingWitness (extI l) q 1 L):¬ConstLoop Y a:=by
  let H:C(I₀×I₀,ℂ):=⟨fun z=>a z.2,a.continuous.comp continuous_snd⟩
  exact actual_essential_terminal (a:=a) (b:=a) (l:=l)
    ⟨H,fun z=>ha z.2,fun _=>rfl,fun _=>rfl,fun _=>hClosed⟩ hF hMap hL hq hW

/-- A loop in a genuine physical open topological disk is
contractible in any physical exterior containing that disk. -/
theorem actual_disk_loop_contracts {Y:Set ℂ}(A:ℂ≃ₜℂ){r:ℝ}(hr:0<r)
    (hV:A '' Metric.ball 0 r⊆Y){b:C(I₀,ℂ)}
    (hb:∀t,b t∈A ''Metric.ball 0 r)(hClosed:b 1=b 0):ConstLoop Y b:=by
  let u:I₀×I₀→ℂ:=fun z=>(1-(z.1:ℝ)) • A.symm (b z.2)
  have hu:Continuous u:=by unfold u;fun_prop
  have hm(z:I₀×I₀):u z∈Metric.ball 0 r:=by
    have hB:A.symm (b z.2)∈Metric.ball 0 r:=by
      obtain ⟨w,hw,he⟩:=hb z.2
      rw [←he,Homeomorph.symm_apply_apply];exact hw
    simpa [u] using (convex_ball (0:ℂ) r) hB (Metric.mem_ball_self hr)
      (sub_nonneg.2 z.1.property.2) z.1.property.1 (by ring)
  let H:C(I₀×I₀,ℂ):=⟨A ∘ u,A.continuous.comp hu⟩
  refine ⟨A 0,H,fun z=>hV (mem_image_of_mem A (hm z)),?_,?_,?_⟩
  · intro t;change A ((1-((0:I₀):ℝ)) • A.symm (b t))=b t;simp
  · intro t;change A ((1-((1:I₀):ℝ)) • A.symm (b t))=A 0;simp
  · intro s;change A ((1-(s:ℝ)) • A.symm (b 1))=A ((1-(s:ℝ)) • A.symm (b 0));rw [hClosed]

end GeneralMultibrot.ActualPrimitivePeripheralEssentialTerminal
#print axioms GeneralMultibrot.ActualPrimitivePeripheralEssentialTerminal.actual_essential_terminal
#print axioms GeneralMultibrot.ActualPrimitivePeripheralEssentialTerminal.actual_disk_loop_contracts
