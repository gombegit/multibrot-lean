/- The exact fine metric τ array underlying a coarse block
and the very same corrected native cross G identify the
coarse recursive omega with the entire ordered fine rank word.
Only high strip connectors are compressed. -/
module
public import GeneralMultibrot.ActualB13HighBlockCompression
public import GeneralMultibrot.ActualB13ForwardRankHighArmExactGaps
public import GeneralMultibrot.ActualPhaseAB10FinitePiecePaths
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 6500000

theorem actual_concatenate_eq_capChain (x:ℂ)(g:ℕ→ℝ→ℂ)(l:ℕ):
    concatenate x g l=capChain x g l:=by
  induction l with
  | zero=>rfl
  | succ l ih=>change join (concatenate x g l) (g l)=join (capChain x g l) (g l);rw[ih]

theorem actual_coarse_high_metric_rank_block
    {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {δ:ℝ}(hδ:0<δ)(l:ℕ)(z:ℕ→ℝ×ℝ)(hz:∀t≤l,δ≤(z t).1)
    (Φ G:ℕ→ℂ→ℂ)(a b:ℕ→ℂ)(g r β q:ℕ→ℝ→ℂ)
    (hΦc:∀m≤l,ContinuousOn (Φ m) 𝔻)
    (hΦm:∀m≤l,MapsTo (Φ m) 𝔻 (positivePostcritical d c)ᶜ)
    (hGc:∀m<l,ContinuousOn (G m) 𝔻)(hGm:∀m<l,MapsTo (G m) 𝔻 𝔻)
    (hP:∀m<l,∀u∈𝔻,Φ (m+1) (G m u)=Φ m u)
    (hMetric:∀m<l,FullPath 𝔻 (a m) (b m) (g m))
    (hStart:∀m<l,G m (b m)=a (m+1))
    (hTail:∀m≤l,FullPath 𝔻 (a m) 0 (r m))
    (hBridge:∀m<l,FullPath 𝔻 (G m 0) 0 (q m))
    (hBridgeEq:∀m<l,EqOn (Φ (m+1)∘q m) (β m) I₁)
    {W H ω:ℝ→ℂ}
    (hW:FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (z 0)) (Φ 0 (a 0)) W)
    (hH:FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (z 0)) (Φ 0 0) H)
    (hOld:Lnd (positivePostcritical d c)ᶜ (join W (Φ 0∘r 0)) H)
    (hω:FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (z l)) (Φ l (a l)) ω)
    (hStep:Lnd (positivePostcritical d c)ᶜ ω
      (join (actualDirectHighAccessBridge hd c (z l).2 (z 0).2 (z l).1 (z 0).1)
        (join W (concatenate (Φ 0 (a 0)) (fun t=>Φ t∘g t) l)))):
    let Hi:=fun t=>actualDirectHighAccessBridge hd c (z (t+1)).2 (z t).2 (z (t+1)).1 (z t).1
    let Ref:=fun t=>branchedLiteralReference (fun _ _=>0) (fun _=>H) (fun n _=>Hi n) (fun n _=>β n) t 0
    Lnd (positivePostcritical d c)ᶜ (join ω (Φ l∘r l)) (Ref l):=by
  intro Hi Ref
  let O:=(positivePostcritical d c)ᶜ
  have hRec:=actual_skipped_sector_literal_class_recursion Φ G a b g r β q hΦc hΦm hGc hGm hP
    hMetric hStart hTail hBridge hBridgeEq hW hOld
  let C:=fun t=>Φ t∘g t
  have hC:∀t<l,FullPath O (Φ t (a t)) (Φ (t+1) (a (t+1))) (C t):=by
    intro t ht
    have h:= (hMetric t ht).compOn (hΦc t ht.le) (hΦm t ht.le)
    have hb:b t∈𝔻:=(hMetric t ht).2.2.2 ▸ (hMetric t ht).2.1 oI
    rw[←hStart t ht,hP t ht _ hb]
    exact h
  have hβ:∀t<l,FullPath O (Φ t 0) (Φ (t+1) 0) (β t):=by
    intro t ht
    have H:=(hBridge t ht).compOn (hΦc (t+1) (by omega)) (hΦm (t+1) (by omega))
    refine ⟨H.1.congr (hBridgeEq t ht).symm,?_,?_,?_⟩
    · intro u hu;rw[←hBridgeEq t ht hu];exact H.2.1 hu
    · rw[←hBridgeEq t ht zI,H.2.2.1,hP t ht _ (mem_ball_self one_pos)]
    · rw[←hBridgeEq t ht oI,H.2.2.2]
  have hComp:=actual_high_low_block_compression hd hc hδ l z (fun t=>Φ t 0) hz H β hH hβ l le_rfl
  let V:=appendLiteralPath W C l
  let T:=Φ l∘r l
  let high:=actualDirectHighAccessBridge hd c (z l).2 (z 0).2 (z l).1 (z 0).1
  have hHigh:FullPath O (directPhysicalStrip hd c (z l)) (directPhysicalStrip hd c (z 0)) high:=
    (actual_high_join_path hd hc hδ (hz l le_rfl) (hz 0 (Nat.zero_le _))).mono inter_subset_right
  have hApp:=actual_append_vs_capChain_class (fun t=>Φ t (a t)) C hW hC
  rw[←actual_concatenate_eq_capChain] at hApp
  have hV:FullPath O (directPhysicalStrip hd c (z 0)) (Φ l (a l)) V:=hRec.1 l le_rfl
  have hT:FullPath O (Φ l (a l)) (Φ l 0) T:=(hTail l le_rfl).compOn (hΦc l le_rfl) (hΦm l le_rfl)
  have hShift:=hHigh.refl_class.cat hApp.symm (hHigh.2.2.2.trans
    (hW.2.2.1.symm.trans (join_zero _ _).symm))
  have hStep':Lnd O ω (join high V):=hStep.trans hShift
  have h1:=hStep'.cat hT.refl_class (hω.2.2.2.trans hT.2.2.1.symm)
  have h2:=actual_landed_concat_assoc hHigh hV hT.asLanded
  have h3:=hHigh.refl_class.cat (hRec.2 l le_rfl)
    (hHigh.2.2.2.trans ((join_zero _ _).trans hV.2.2.1).symm)
  exact h1.trans (h2.trans (h3.trans hComp.symm))

end GeneralMultibrot.ActualNormalizedFilledEnd
