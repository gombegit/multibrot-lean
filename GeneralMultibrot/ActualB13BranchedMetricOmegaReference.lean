/-  The actual high/radial metric recursion has the same branched
literal reference as the same-F dictionary. This is a full path-class
invariant; each retained β is used in its true order. -/
module
public import GeneralMultibrot.ActualB13OmegaWithLiteralHighAndRadial
public import GeneralMultibrot.ActualB13BranchedLiteralReferenceCmp
@[expose] public section
noncomputable section
open Set Metric Topology Function
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 4000000

theorem actual_branched_high_radial_metric_reference
    {O:Set ℂ}(J:ℕ)(I:ℕ→Set ℕ)(par:ℕ→ℕ→ℕ)
    (hPar:∀n<J,∀κ∈I (n+1),par n κ∈I n)
    (Φ:ℕ→ℕ→ℂ→ℂ)(G:ℕ→ℕ→ℂ→ℂ)
    (hΦc:∀n≤J,∀κ∈I n,ContinuousOn (Φ n κ) 𝔻)
    (hΦm:∀n≤J,∀κ∈I n,MapsTo (Φ n κ) 𝔻 O)
    (hGc:∀n<J,∀κ∈I (n+1),ContinuousOn (G n κ) 𝔻)
    (hGm:∀n<J,∀κ∈I (n+1),MapsTo (G n κ) 𝔻 𝔻)
    (hProj:∀n<J,∀κ∈I (n+1),∀z∈𝔻,Φ (n+1) κ (G n κ z)=Φ n (par n κ) z)
    (p a₀ a b:ℕ→ℕ→ℂ)
    (ω radial r high τ rβ β init:ℕ→ℕ→ℝ→ℂ)
    (hω:∀n≤J,∀κ∈I n,FullPath O (p n κ) (Φ n κ (a₀ n κ)) (ω n κ))
    (hRad:∀n≤J,∀κ∈I n,FullPath 𝔻 (a₀ n κ) (a n κ) (radial n κ))
    (hR:∀n≤J,∀κ∈I n,FullPath 𝔻 (a n κ) 0 (r n κ))
    (hHigh:∀n<J,∀κ∈I (n+1),FullPath O (p (n+1) κ) (p n (par n κ)) (high n κ))
    (hT:∀n<J,∀κ∈I (n+1),FullPath 𝔻 (a n (par n κ)) (b n κ) (τ n κ))
    (hPin:∀n<J,∀κ∈I (n+1),G n κ (b n κ)=a₀ (n+1) κ)
    (hBeta:∀n<J,∀κ∈I (n+1),FullPath 𝔻 (G n κ 0) 0 (rβ n κ))
    (hBetaP:∀n<J,∀κ∈I (n+1),EqOn (Φ (n+1) κ∘rβ n κ) (β n κ) I₁)
    (hStep:∀n<J,∀κ∈I (n+1),Lnd O (ω (n+1) κ)
      (join (high n κ) (join (ω n (par n κ))
        (join (Φ n (par n κ)∘radial n (par n κ)) (Φ n (par n κ)∘τ n κ)))))
    (hInit:∀κ∈I 0,Lnd O
      (join (ω 0 κ) (join (Φ 0 κ∘radial 0 κ) (Φ 0 κ∘r 0 κ))) (init 0 κ)):
    let Ref:=branchedLiteralReference par (init 0) high β
    ∀n≤J,∀κ∈I n,
      FullPath O (p n κ) (Φ n κ 0) (Ref n κ)∧
      Lnd O (join (ω n κ) (join (Φ n κ∘radial n κ) (Φ n κ∘r n κ))) (Ref n κ):=by
  intro Ref
  have hFullTail:∀n≤J,∀κ∈I n,
      FullPath O (p n κ) (Φ n κ 0)
        (join (ω n κ) (join (Φ n κ∘radial n κ) (Φ n κ∘r n κ))):=by
    intro n hn κ hκ
    exact (hω n hn κ hκ).cat
      (((hRad n hn κ hκ).compOn (hΦc n hn κ hκ) (hΦm n hn κ hκ)).cat
        ((hR n hn κ hκ).compOn (hΦc n hn κ hκ) (hΦm n hn κ hκ)))
  intro n
  induction n with
  | zero=>
    intro hn κ hκ
    have hc:=hInit κ hκ
    have hp:=hFullTail 0 hn κ hκ
    have F:FullPath O (p 0 κ) (Φ 0 κ 0) (init 0 κ):=by
      have Q:=hc.right_path
      refine ⟨Q.1,?_,hc.ends.1.symm.trans hp.2.2.1,hc.ends.2.symm.trans hp.2.2.2⟩
      intro t ht
      by_cases he:t=1
      · rw[he,←hc.ends.2]
        exact hp.2.1 oI
      · exact Q.2.1 ⟨ht.1,lt_of_le_of_ne ht.2 he⟩
    exact ⟨F,hc⟩
  | succ n ih=>
    intro hn κ hκ
    have hnJ:n<J:=by omega
    have hκ₀:=hPar n hnJ κ hκ
    obtain ⟨hOldFull,hOld⟩:=ih hnJ.le (par n κ) hκ₀
    have hRad':FullPath 𝔻 (G n κ (b n κ)) (a (n+1) κ) (radial (n+1) κ):=by
      rw[hPin n hnJ κ hκ]
      exact hRad _ hn _ hκ
    have hNext:=actual_native_omega_high_radial_rank_step
      (hΦc n hnJ.le _ hκ₀) (hΦm n hnJ.le _ hκ₀)
      (hΦc _ hn _ hκ) (hΦm _ hn _ hκ)
      (hGc n hnJ κ hκ) (hGm n hnJ κ hκ) (hProj n hnJ κ hκ)
      (hHigh n hnJ κ hκ) (hω n hnJ.le _ hκ₀) (hRad n hnJ.le _ hκ₀)
      (hT n hnJ κ hκ) (hR n hnJ.le _ hκ₀) hRad' (hR _ hn _ hκ)
      (hBeta n hnJ κ hκ) (hBetaP n hnJ κ hκ) hOld (hStep n hnJ κ hκ)
    have hB:= (hBeta n hnJ κ hκ).compOn (hΦc _ hn _ hκ) (hΦm _ hn _ hκ)
    have hβ:FullPath O (Φ n (par n κ) 0) (Φ (n+1) κ 0) (β n κ):=by
      have he:=hProj n hnJ κ hκ 0 (mem_ball_self one_pos)
      rw[he] at hB
      have hEq:=hBetaP n hnJ κ hκ
      exact ⟨hB.1.congr hEq.symm,fun t ht=>hEq ht ▸ hB.2.1 ht,
        (hEq zI).symm.trans hB.2.2.1,(hEq oI).symm.trans hB.2.2.2⟩
    have hc:=hNext.trans (actual_landed_concat_assoc (hHigh n hnJ κ hκ) hOldFull hβ.asLanded)
    exact ⟨(hHigh n hnJ κ hκ).cat (hOldFull.cat hβ),hc⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
