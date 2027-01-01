/- Actual raw-gaps under one full old return. The entire wrapped
rank gap is replaced by the literal parent characteristic ray
loop between A and B, with its two exact integer exterior-turn
factors. This does NOT assert the parent loop is null. -/
module
public import GeneralMultibrot.ActualB13ForwardGapFixedE
public import GeneralMultibrot.ActualB13HighArmIntegerTurns
public import GeneralMultibrot.ActualB13HighGapIntegerNontrivial
@[expose] public section
noncomputable section
open Filter hiding join
open Set Topology Complex Function Metric
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 3200000

theorem actual_full_high_integer_turn {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H A₀:ℝ}(hH:0<H)(k:ℤ):
    FullPath (positivePostcritical d c)ᶜ
      (directPhysicalStrip hd c (H,A₀)) (directPhysicalStrip hd c (H,A₀))
      (highPhysicalTurn hd c H A₀ k):=by
  refine ⟨(continuousOn_directPhysicalStrip hd hc).comp
      (show Continuous (fun t:ℝ=>(H,A₀+(k:ℝ)*t)) by fun_prop).continuousOn
      (fun _ _=>hH),?_,?_,?_⟩
  · intro t ht he
    have hh:=directPhysicalStrip_green hd hc (q:=(H,A₀+(k:ℝ)*t)) hH
    have hz:=greenPotential_zero_of_mem_filled hd (actual_positive_postcritical_in_filled hd hc he)
    change greenPotential d c (highPhysicalTurn hd c H A₀ k t)=H at hh
    rw[hh] at hz
    exact hH.ne' hz
  · simp[highPhysicalTurn]
  · simp[highPhysicalTurn,directPhysicalStrip,phaseAngle_add_int]

theorem actual_shifted_characteristic_gap_word {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∉positivePostcritical d c)
    {H A₀ A B:ℝ}(hH:0<H)
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)(j k:ℤ):
    let C:=join (highPhysicalArm hd c a H A₀ B) (reversePath (highPhysicalArm hd c a H A₀ A))
    Lnd (positivePostcritical d c)ᶜ
      (join (highPhysicalArm hd c a H A₀ (B+j)) (reversePath (highPhysicalArm hd c a H A₀ (A+k))))
      (join (join (highPhysicalTurn hd c H A₀ j) C) (reversePath (highPhysicalTurn hd c H A₀ k))):=by
  intro C
  let p:=directPhysicalStrip hd c (H,A₀)
  let O:=(positivePostcritical d c)ᶜ
  let RA:=highPhysicalArm hd c a H A₀ A
  let RB:=highPhysicalArm hd c a H A₀ B
  let Tj:=highPhysicalTurn hd c H A₀ j
  let Tk:=highPhysicalTurn hd c H A₀ k
  have PA:FullPath O p a RA:=actual_safe_high_arm_full hd hc hH hA ha
  have PB:FullPath O p a RB:=actual_safe_high_arm_full hd hc hH hB ha
  have Pj:FullPath O p p Tj:=actual_full_high_integer_turn hd hc hH j
  have Pk:FullPath O p p Tk:=actual_full_high_integer_turn hd hc hH k
  have PC:FullPath O p p C:=PB.cat PA.reverse
  have hR:=actual_high_physical_turn_arm hd hc (A₀:=A₀) hH hB j
  have hL:=actual_high_physical_turn_arm hd hc (A₀:=A₀) hH hA k
  have hEnd:highPhysicalArm hd c a H A₀ (A+k) 1∈O:=by simpa[highPhysicalArm,O] using ha
  have hRev:=hL.symm.reverse hEnd
  have hJoin:=hR.symm.cat hRev (by simp[highPhysicalArm,reversePath])
  rw[actual_reverse_join_eq (Pk.2.2.2.trans PA.2.2.1.symm)] at hJoin
  have h1:=actual_landed_concat_assoc Pj PB (PA.reverse.cat Pk.reverse).asLanded
  have h2:=actual_landed_concat_assoc PB PA.reverse Pk.reverse.asLanded
  have h3:=Pj.refl_class.cat h2.symm (by rw[Pj.2.2.2,join_zero,PB.2.2.1])
  have h4:=actual_landed_concat_assoc Pj PC Pk.reverse.asLanded
  exact hJoin.trans (h1.trans (h3.trans h4.symm))

/-- Concrete actual relative word, one adjacent gap and one
full return P. All data are the SAME actual raw R. -/
theorem actual_raw_gap_full_return_word {d P:ℕ}{hd:2≤d}{c a:ℂ}
    (hc:c∈RepellingInfinite d)(hP:0<P)(ha:(criticalIter d c)^[P] a=a)
    {A B H:ℝ}{Q W:Set ℂ}(R:RawRankCensus hd c P a A B H Q W)
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)
    (hCyc:∀j,R.w j=R.v (rankSuccessor hd j))
    (j:Fin d){H₀ A₀:ℝ}(hH₀:0<H₀):
    let f:ℂ→ℂ:=(criticalIter d c)^[P]
    let D:ℝ:=(d:ℝ)^P
    let j':=rankSuccessor hd j
    let gap:=join (highPhysicalArm hd c (R.w j) H₀ A₀ (R.Vall j))
      (reversePath (highPhysicalArm hd c (R.v j') H₀ A₀ (R.Uall j')))
    let C:=join (highPhysicalArm hd c a (D*H₀) (D*A₀) B)
      (reversePath (highPhysicalArm hd c a (D*H₀) (D*A₀) A))
    Lnd (positivePostcritical d c)ᶜ (f∘gap)
      (join (join (highPhysicalTurn hd c (D*H₀) (D*A₀) (R.k j)) C)
        (reversePath (highPhysicalTurn hd c (D*H₀) (D*A₀) (R.k j')))):=by
  intro f D j' gap C
  have hD:0<D:=by dsimp[D];positivity
  have haSafe:a∉positivePostcritical d c:=actual_preperiodic_forward_avoids_postcritical hc hP
    (m:=0) (by simpa using ha) 0
  have hw:(criticalIter d c)^[P] (R.w j)=a:=by
    have h:(R.w j)∈{z|z∈Q∧(criticalIter d c)^[P] z=a}:=R.wFiber ▸ mem_range_self j
    exact h.2
  have hv:(criticalIter d c)^[P] (R.v j')=a:=by
    have h:(R.v j')∈{z|z∈Q∧(criticalIter d c)^[P] z=a}:=R.vFiber ▸ mem_range_self j'
    exact h.2
  have hWord:=actual_shifted_characteristic_gap_word hd hc.1 haSafe (mul_pos hD hH₀)
    (A₀:=D*A₀) hA hB (R.k j) (R.k j')
  refine hWord.congr ?_ (fun _ _=>rfl)
  intro t ht
  change join _ _ t=(f∘gap) t
  by_cases h:t≤1/2
  · simp only[gap,Function.comp_apply,join,if_pos h]
    have hE:=actual_highPhysicalArm_iterate_pointwise hd hc.1 hH₀ P
      (x:=R.w j) (A₀:=A₀) (A:=R.Vall j) (t:=2*t) ⟨by linarith[ht.1],by linarith⟩
    rw[hw,R.right j] at hE
    exact hE.symm
  · simp only[gap,Function.comp_apply,join,if_neg h,reversePath]
    have hE:=actual_highPhysicalArm_iterate_pointwise hd hc.1 hH₀ P
      (x:=R.v j') (A₀:=A₀) (A:=R.Uall j') (t:=1-(2*t-1))
      ⟨by linarith[ht.2],by linarith⟩
    rw[hv,R.left j'] at hE
    exact hE.symm

/-- Exact nonabelian cancellation of shared intermediate turns.
There is no winding-number-only substitution here; all remaining
parent characteristic loops are retained in their original order. -/
theorem actual_telescope_parent_loop_word {O:Set ℂ}{p:ℂ}
    (T:ℕ→ℝ→ℂ)(C:ℝ→ℂ)(hT:∀j,FullPath O p p (T j))
    (hC:FullPath O p p C)(m:ℕ):
    let G:=fun j=>join (join (T j) C) (reversePath (T (j+1)))
    Lnd O (capChain p G m)
      (join (join (T 0) (capChain p (fun _=>C) m)) (reversePath (T m))):=by
  intro G
  have hp:p∈O:=by rw[←hC.2.2.1];exact hC.2.1 zI
  have hB(j:ℕ):FullPath O p p (G j):=(hT j |>.cat hC).cat (hT (j+1)).reverse
  have hPC(j:ℕ):FullPath O p p (capChain p (fun _=>C) j):=
    actual_cap_chain_full_path (fun _=>p) (fun _=>C) hp (fun _ _=>hC)
  have hPG(j:ℕ):FullPath O p p (capChain p G j):=
    actual_cap_chain_full_path (fun _=>p) G hp (fun l _=>hB l)
  have hInv(j:ℕ):reversePath (reversePath (T j))=T j:=by
    funext t
    simp only[reversePath,sub_sub_cancel]
  induction m with
  | zero=>
    have h:=actual_full_right_const (hT 0)
    have h1:=h.cat (hT 0).reverse.refl_class (by
      rw[join_one,(hT 0).reverse.2.2.1])
    exact (h1.trans (actual_full_arm_inverse_cancel (hT 0))).symm
  | succ m ih=>
    let A:=join (T 0) (capChain p (fun _=>C) m)
    let R:=reversePath (T m)
    let S:=reversePath (T (m+1))
    have hA:FullPath O p p A:=(hT 0).cat (hPC m)
    have hR:FullPath O p p R:=(hT m).reverse
    have hS:FullPath O p p S:=(hT (m+1)).reverse
    have hTC:= (hT m).cat hC
    have h1:=ih.cat (hB m).refl_class ((hPG m).2.2.2.trans (hB m).2.2.1.symm)
    have h2:=actual_landed_concat_assoc hA hR (hB m).asLanded
    have h3:=actual_landed_concat_assoc hR hTC hS.asLanded
    have hCancel:Lnd O (join R (join (T m) C)) C:=by
      simpa only[R,hInv m] using actual_reference_arm_cancel hR hC.asLanded
    have h4:=hCancel.cat hS.refl_class
      (((hR.cat hTC).2.2.2).trans hS.2.2.1.symm)
    have h5:=hA.refl_class.cat (h3.symm.trans h4)
      (hA.2.2.2.trans (hR.cat (hTC.cat hS)).2.2.1.symm)
    have h6:=actual_landed_concat_assoc hA hC hS.asLanded
    have h7:=actual_landed_concat_assoc (hT 0) (hPC m) hC.asLanded
    have h8:=h7.cat hS.refl_class ((hA.cat hC).2.2.2.trans hS.2.2.1.symm)
    exact h1.trans (h2.trans (h5.trans (h6.symm.trans h8)))

/-- Whole ACTUAL omitted prefix under a full old return P.
The entire ordered product is reduced to exactly k.val copies
of the one parent characteristic loop, framed by the first
and last true exterior integer turns. -/
theorem actual_raw_gap_full_return_telescope {d P:ℕ}{hd:2≤d}{c a:ℂ}
    (hc:c∈RepellingInfinite d)(hP:0<P)(ha:(criticalIter d c)^[P] a=a)
    {A B H:ℝ}{Q W:Set ℂ}(R:RawRankCensus hd c P a A B H Q W)
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)
    (hCyc:∀j,R.w j=R.v (rankSuccessor hd j))
    (k:Fin d){H₀ A₀:ℝ}(hH₀:0<H₀):
    let f:ℂ→ℂ:=(criticalIter d c)^[P]
    let D:ℝ:=(d:ℝ)^P
    let p:=directPhysicalStrip hd c (H₀,A₀)
    let p':=directPhysicalStrip hd c (D*H₀,D*A₀)
    let T(j:ℕ):ℝ→ℂ:=if hj:j<d then highPhysicalTurn hd c (D*H₀) (D*A₀) (R.k ⟨j,hj⟩) else fun _=>p'
    let gap(j:ℕ):ℝ→ℂ:=if hj:j<d then
      join (highPhysicalArm hd c (R.w ⟨j,hj⟩) H₀ A₀ (R.Vall ⟨j,hj⟩))
        (reversePath (highPhysicalArm hd c (R.v (rankSuccessor hd ⟨j,hj⟩))
          H₀ A₀ (R.Uall (rankSuccessor hd ⟨j,hj⟩)))) else fun _=>p
    let C:=join (highPhysicalArm hd c a (D*H₀) (D*A₀) B)
      (reversePath (highPhysicalArm hd c a (D*H₀) (D*A₀) A))
    Lnd (positivePostcritical d c)ᶜ (f∘capChain p gap k.val)
      (join (join (T 0) (capChain p' (fun _=>C) k.val)) (reversePath (T k.val))):=by
  intro f D p p' T gap C
  let O:=(positivePostcritical d c)ᶜ
  have hD:0<D:=by dsimp[D];positivity
  have hDH:=mul_pos hD hH₀
  have haSafe:a∉positivePostcritical d c:=by
    simpa using actual_preperiodic_forward_avoids_postcritical hc hP (m:=0) (by simpa using ha) 0
  have hQ:FullPath O p' p' C:=
    (actual_safe_high_arm_full hd hc.1 hDH hB haSafe).cat
      (actual_safe_high_arm_full hd hc.1 hDH hA haSafe).reverse
  have hp':p'∈O:=by rw[←hQ.2.2.1];exact hQ.2.1 zI
  have hT(j:ℕ):FullPath O p' p' (T j):=by
    by_cases hj:j<d
    · simpa[T,hj] using actual_full_high_integer_turn hd hc.1 hDH (A₀:=D*A₀) (R.k ⟨j,hj⟩)
    · simpa[T,hj] using (show FullPath O p' p' (fun _=>p') from ⟨continuousOn_const,fun _ _=>hp',rfl,rfl⟩)
  have hp:p∈O:=by
    have h:=actual_safe_high_arm_full hd hc.1 hH₀ hA haSafe (A₀:=A₀)
    dsimp only [p]; rw[←h.2.2.1];exact h.2.1 zI
  have hF0:f p=p':=directPhysicalStrip_iterate hd hc.1 (q := (H₀, A₀)) hH₀ P
  have hG(j:ℕ)(hj:j<k.val):FullPath O p p (gap j):=by
    have hDj:j<d:=hj.trans k.isLt
    let u:Fin d:=⟨j,hDj⟩
    have hv:(criticalIter d c)^[P] (R.v (rankSuccessor hd u))=a:=by
      have h:(R.v (rankSuccessor hd u))∈{z|z∈Q∧(criticalIter d c)^[P] z=a}:=
        R.vFiber ▸ mem_range_self _
      exact h.2
    have hSafe:R.v (rankSuccessor hd u)∉positivePostcritical d c:=by
      simpa using actual_preperiodic_forward_avoids_postcritical hc hP (m:=P)
        (show (criticalIter d c)^[P] ((criticalIter d c)^[P] (R.v (rankSuccessor hd u)))=
          (criticalIter d c)^[P] (R.v (rankSuccessor hd u)) by rw[hv];exact ha) 0
    have hL:=actual_safe_high_arm_full hd hc.1 hH₀ (A₀:=A₀) (R.vLand (rankSuccessor hd u)) hSafe
    have hR:=actual_safe_high_arm_full hd hc.1 hH₀ (A₀:=A₀) (R.wLand u) ((hCyc u).symm ▸ hSafe)
    have hR':FullPath O p (R.v (rankSuccessor hd u)) (highPhysicalArm hd c (R.w u) H₀ A₀ (R.Vall u)):=by
      rw[←hCyc u];exact hR
    simpa[gap,hDj,u] using hR'.cat hL.reverse
  let G(j:ℕ):ℝ→ℂ:=join (join (T j) C) (reversePath (T (j+1)))
  have hG'(j:ℕ)(hj:j<k.val):FullPath O p' p' (G j):=
    ((hT j).cat hQ).cat (hT (j+1)).reverse
  have hRel(j:ℕ)(hj:j<k.val):Lnd O (f∘gap j) (G j):=by
    have hDj:j<d:=hj.trans k.isLt
    have hDnext:j+1<d:=by have:=k.isLt;omega
    let u:Fin d:=⟨j,hDj⟩
    have hSucc:rankSuccessor hd u=⟨j+1,hDnext⟩:=
      Fin.ext (Nat.mod_eq_of_lt hDnext)
    have h:=actual_raw_gap_full_return_word hc hP ha R hA hB hCyc u hH₀ (A₀:=A₀)
    simpa[gap,G,T,hDj,hDnext,u,hSucc] using h
  have hWord:=actual_finite_cap_chain_transport (fun _=>p) (fun _=>p') gap G f hp hp' hF0 hG hG' hRel
  exact hWord.trans (actual_telescope_parent_loop_word T C hT hQ k.val)

end GeneralMultibrot.ActualNormalizedFilledEnd
