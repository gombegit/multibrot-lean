/- One comparison map for all literal recursive metric-reference
access words, without requiring these auxiliary proper accesses
to be literal polynomial iterates of one another. Their role is
to identify F/Ψ on every marked meridian; the separately fixed
true E family still has its own exact E_step. High connectors
are genuine exterior paths at the common calibrated height. -/
module
public import GeneralMultibrot.ActualB13TrueForwardAccessFromRayPt
public import GeneralMultibrot.ActualB13SkippedSectorLiteralClassRecursion
public import GeneralMultibrot.ActualB13HighArmBaseChange
public import GeneralMultibrot.ActualB13OrderedFullPartialBridgeTransport
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 3500000

/-- Literal ancestor recursion, keeping every complete/partial
cap in the selected bridge. No suppressed winding factors. -/
def branchedLiteralReference (par:ℕ→ℕ→ℕ)(init:ℕ→ℝ→ℂ)
    (high bridge:ℕ→ℕ→ℝ→ℂ):ℕ→ℕ→ℝ→ℂ
  | 0,k=>init k
  | n+1,k=>join (high n k)
      (join (branchedLiteralReference par init high bridge n (par n k)) (bridge n k))

theorem actual_branched_literal_reference_transport
    {d M J:ℕ}(hd:2≤d){a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {δ:ℝ}(hδ:0<δ)(F:ℂ≃ₜℂ)
    (hOuter:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (I:ℕ→Set ℕ)(par:ℕ→ℕ→ℕ)(hPar:∀n<J,∀κ∈I (n+1),par n κ∈I n)
    (H A:ℕ→ℕ→ℝ)(hH:∀n≤J,∀κ∈I n,δ≤H n κ)
    (x y:ℕ→ℕ→ℂ)(init init':ℕ→ℝ→ℂ)(β β':ℕ→ℕ→ℝ→ℂ)
    (hInit:∀κ∈I 0,FullPath (finitePostcritical d a M)ᶜ
      (directPhysicalStrip hd a (H 0 κ,A 0 κ)) (x 0 κ) (init κ))
    (hInit':∀κ∈I 0,FullPath (finitePostcritical d b M)ᶜ
      (directPhysicalStrip hd b (H 0 κ,A 0 κ)) (y 0 κ) (init' κ))
    (hInitC:∀κ∈I 0,Lnd (finitePostcritical d b M)ᶜ (F∘init κ) (init' κ))
    (hβ:∀n<J,∀κ∈I (n+1),FullPath (finitePostcritical d a M)ᶜ
      (x n (par n κ)) (x (n+1) κ) (β n κ))
    (hβ':∀n<J,∀κ∈I (n+1),FullPath (finitePostcritical d b M)ᶜ
      (y n (par n κ)) (y (n+1) κ) (β' n κ))
    (hβC:∀n<J,∀κ∈I (n+1),Lnd (finitePostcritical d b M)ᶜ (F∘β n κ) (β' n κ)):
    let high_a:=fun n κ=>actualDirectHighAccessBridge hd a (A (n+1) κ) (A n (par n κ))
      (H (n+1) κ) (H n (par n κ))
    let high_b:=fun n κ=>actualDirectHighAccessBridge hd b (A (n+1) κ) (A n (par n κ))
      (H (n+1) κ) (H n (par n κ))
    let R:=branchedLiteralReference par init high_a β
    let R':=branchedLiteralReference par init' high_b β'
    ∀n≤J,∀κ∈I n,
      FullPath (finitePostcritical d a M)ᶜ (directPhysicalStrip hd a (H n κ,A n κ)) (x n κ) (R n κ)∧
      FullPath (finitePostcritical d b M)ᶜ (directPhysicalStrip hd b (H n κ,A n κ)) (y n κ) (R' n κ)∧
      Lnd (finitePostcritical d b M)ᶜ (F∘R n κ) (R' n κ):=by
  intro high_a high_b R R'
  let Oa:=(finitePostcritical d a M)ᶜ
  let Ob:=(finitePostcritical d b M)ᶜ
  -- Every high connector lies in the true exterior. Use the direct
  -- physical path proof independently for M=0 as well.
  have hHigh{c:ℂ}(hc:c∈multibrotSet d){h k U V:ℝ}(hh:0<h)(hk:0<k):
      FullPath (finitePostcritical d c M)ᶜ (directPhysicalStrip hd c (h,U))
        (directPhysicalStrip hd c (k,V)) (actualDirectHighAccessBridge hd c U V h k):=by
    let q:ℝ→ℝ×ℝ:=fun t=>((1-t)*h+t*k,(1-t)*U+t*V)
    have hPos:∀t∈I₁,0<(q t).1:=by
      intro t ht
      dsimp[q]
      by_cases he:t=0
      · simp[he,hh]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hh.le)
          (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm he)) hk)
    refine ⟨(continuousOn_directPhysicalStrip hd hc).comp
      (show Continuous q by dsimp[q];fun_prop).continuousOn (fun t ht=>hPos t ht),?_,?_,?_⟩
    · intro t ht hz
      have he:=greenPotential_zero_of_mem_filled hd
        (actual_positive_postcritical_in_filled hd hc (finitePostcritical_subset_positive d c M hz))
      change greenPotential d c (directPhysicalStrip hd c (q t))=0 at he
      rw[directPhysicalStrip_green hd hc (hPos t ht)] at he
      exact (hPos t ht).ne' he
    · simp[actualDirectHighAccessBridge]
    · simp[actualDirectHighAccessBridge]
  intro n
  induction n with
  | zero=>intro _ κ hκ;exact ⟨hInit κ hκ,hInit' κ hκ,hInitC κ hκ⟩
  | succ n ih=>
    intro hn κ hκ
    have hnJ:n<J:=by omega
    have hp:=hPar n hnJ κ hκ
    obtain ⟨hRa,hRb,hRC⟩:=ih hnJ.le (par n κ) hp
    have hPa:=hβ n hnJ κ hκ
    have hPb:=hβ' n hnJ κ hκ
    have hHA:FullPath Oa (directPhysicalStrip hd a (H (n+1) κ,A (n+1) κ))
        (directPhysicalStrip hd a (H n (par n κ),A n (par n κ))) (high_a n κ):=
      hHigh ha (hδ.trans_le (hH _ hn κ hκ)) (hδ.trans_le (hH _ hnJ.le _ hp))
    have hHB:FullPath Ob (directPhysicalStrip hd b (H (n+1) κ,A (n+1) κ))
        (directPhysicalStrip hd b (H n (par n κ),A n (par n κ))) (high_b n κ):=
      hHigh hb (hδ.trans_le (hH _ hn κ hκ)) (hδ.trans_le (hH _ hnJ.le _ hp))
    have hHE:EqOn (F∘high_a n κ) (high_b n κ) I₁:=by
      intro t ht
      change F (directPhysicalStrip hd a ((1-t)*H (n+1) κ+t*H n (par n κ),
        (1-t)*A (n+1) κ+t*A n (par n κ)))=_
      apply hOuter
      have H1:=mul_le_mul_of_nonneg_left (hH _ hn κ hκ) (sub_nonneg.2 ht.2)
      have H2:=mul_le_mul_of_nonneg_left (hH _ hnJ.le _ hp) ht.1
      nlinarith
    have hHighC:Lnd Ob (F∘high_a n κ) (high_b n κ):=
      hHB.refl_class.congr (fun _ ht=>(hHE ht).symm) (fun _ _=>rfl)
    have hInside:=hRC.cat (hβC n hnJ κ hκ)
      (congrArg F (hRa.2.2.2.trans hPa.2.2.1.symm))
    have hWhole:=hHighC.cat hInside (by
      rw[join_zero,Function.comp_apply,Function.comp_apply,hHA.2.2.2,hRa.2.2.1])
    refine ⟨hHA.cat (hRa.cat hPa),hHB.cat (hRb.cat hPb),?_⟩
    simpa only[R,R',branchedLiteralReference,comp_join_eq] using hWhole

theorem actual_reference_terminal_pair_transport {O O':Set ℂ}{a b x y:ℂ}
    (F:ℂ→ℂ){R R' g g':ℝ→ℂ}
    (hR:FullPath O a x R)(hR':FullPath O' b y R')
    (hG:LandedPath O x (g 1) g)(hG':LandedPath O' y (g' 1) g')
    (hRC:Lnd O' (F∘R) R')(hGC:Lnd O' (F∘g) g'):
    Lnd O' (F∘join R g) (join R' g'):=by
  rw[comp_join_eq]
  exact hRC.cat hGC (congrArg F (hR.2.2.2.trans hG.2.2.1.symm))

end GeneralMultibrot.ActualNormalizedFilledEnd
