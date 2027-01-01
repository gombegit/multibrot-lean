/- One coarse reference step starts at the old ye rim. Insert
the actual chart radial to ya, retain its same native integer
and oldLift label, and then consume the exact l fine τ pieces.
The next reference still ends at its actual normalized ye-rim
disk completion. -/
module
public import GeneralMultibrot.ActualB13CoarseRankBlockClass
public import GeneralMultibrot.ActualB13CoarseRimRadialCompletion
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 4500000

theorem actual_coarse_rank_reference_with_rim_radial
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
    {x:ℂ}{ωold rad completion H ωnew τ:ℝ→ℂ}
    (hωold:FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (z 0)) x ωold)
    (hRad:FullPath (positivePostcritical d c)ᶜ x (Φ 0 (a 0)) rad)
    (hCompletion:FullPath (positivePostcritical d c)ᶜ x (Φ 0 0) completion)
    (hRadCompletion:Lnd (positivePostcritical d c)ᶜ (join rad (Φ 0∘r 0)) completion)
    (hH:FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (z 0)) (Φ 0 0) H)
    (hOld:Lnd (positivePostcritical d c)ᶜ (join ωold completion) H)
    (hτ:FullPath (positivePostcritical d c)ᶜ (Φ 0 (a 0)) (Φ l (a l)) τ)
    (hτEq:τ=concatenate (Φ 0 (a 0)) (fun t=>Φ t∘g t) l)
    (hωnew:FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (z l)) (Φ l (a l)) ωnew)
    (hStep:Lnd (positivePostcritical d c)ᶜ ωnew
      (join (actualDirectHighAccessBridge hd c (z l).2 (z 0).2 (z l).1 (z 0).1)
        (join ωold (join rad τ)))):
    let Hi:=fun t=>actualDirectHighAccessBridge hd c (z (t+1)).2 (z t).2 (z (t+1)).1 (z t).1
    let Ref:=fun t=>branchedLiteralReference (fun _ _=>0) (fun _=>H) (fun n _=>Hi n) (fun n _=>β n) t 0
    Lnd (positivePostcritical d c)ᶜ (join ωnew (Φ l∘r l)) (Ref l):=by
  intro Hi Ref
  let high:=actualDirectHighAccessBridge hd c (z l).2 (z 0).2 (z l).1 (z 0).1
  let O:=(positivePostcritical d c)ᶜ
  have hHigh:FullPath O (directPhysicalStrip hd c (z l)) (directPhysicalStrip hd c (z 0)) high:=
    (actual_high_join_path hd hc hδ (hz l le_rfl) (hz 0 (Nat.zero_le _))).mono inter_subset_right
  have hR0:FullPath O (Φ 0 (a 0)) (Φ 0 0) (Φ 0∘r 0):=
    (hTail 0 (Nat.zero_le _)).compOn (hΦc 0 (Nat.zero_le _)) (hΦm 0 (Nat.zero_le _))
  have hAssoc:=actual_landed_concat_assoc hωold hRad hR0.asLanded
  have hRe:=hωold.refl_class.cat hRadCompletion
    (hωold.2.2.2.trans ((join_zero _ _).trans hRad.2.2.1).symm)
  have hOld':Lnd O (join (join ωold rad) (Φ 0∘r 0)) H:=
    hAssoc.trans (hRe.trans hOld)
  have hAssoc':=actual_landed_concat_assoc hωold hRad hτ.asLanded
  have hStep':Lnd O ωnew (join high (join (join ωold rad) τ)):=
    hStep.trans (hHigh.refl_class.cat hAssoc'.symm
      (hHigh.2.2.2.trans ((join_zero _ _).trans hωold.2.2.1).symm))
  rw[hτEq] at hStep'
  exact actual_coarse_high_metric_rank_block hd hc hδ l z hz Φ G a b g r β q hΦc hΦm
    hGc hGm hP hMetric hStart hTail hBridge hBridgeEq (hωold.cat hRad) hH hOld' hωnew hStep'

end GeneralMultibrot.ActualNormalizedFilledEnd
