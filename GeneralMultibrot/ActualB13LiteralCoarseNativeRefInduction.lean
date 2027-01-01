/- The actual full all-access native class at sampled coarse
levels. Every block uses the literally retained fine metric g,
the actual native correction G, the same block ancestry and
the same ordered β from the horizon-independent rank family. -/
module
public import GeneralMultibrot.ActualB13CoarseReferenceWithRimRadial
public import GeneralMultibrot.ActualB13FineBlockNativeData
public import GeneralMultibrot.ActualB13LiteralEauxRegistryAtAllHorizons
public import GeneralMultibrot.ActualB13ActualSideOmegaFromMetric
@[expose] public section
noncomputable section
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal (add_mem)
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB14PieceQc
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 10000000

theorem actual_native_old_rim_projection
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n:ℕ)(i:Fin (T.p n)){θ Cref:ℝ}(Q:LocalStrips T n i θ Cref)
    (χ:ℂ≃ₜℂ){h Rχ r₀:ℝ}(hR:0<Rχ)(hh:0<h)(hhθ:h<θ)
    (h0:r₀≤heightRadius h)(hχ:∀z∉T.K n i,r₀≤‖T.θ n i z‖→χ z=T.θ n i z/(Rχ:ℂ))
    (u:Fin (T.q n))(k:ℤ):
    Q.Φ (Q.oldLift u ((h:ℂ)*I+k))=χ.symm (heightRadius h/(Rχ:ℂ)):=by
  have hS:((h:ℂ)*I)∈S θ:=by simpa [S] using And.intro hh hhθ
  have hShift:((h:ℂ)*I+k)∈S θ:=add_mem hS k
  rw[show Q.Φ (Q.oldLift u ((h:ℂ)*I+k))=ordinaryPx (T.φ n i) ((h:ℂ)*I+k) from Q.oldProject u _ hShift,
    ordinaryPx_add_int]
  exact (actual_ordinary_metric_rim_point (T.exterior n i) χ hR hh h0 hχ).symm

def actualAccessNativeCompletion
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (Q:∀n i,LocalStrips T n i θ Cref)(h:ℝ)(n k:ℕ):ℝ→ℂ:=
  let i:=actualTowerIndex T n k
  let U:=actualNativeDeparture R hK k n
  (Q n i).Φ∘actualNativeBlockTail ((Q n i).oldLift U.label ((h:ℂ)*I+U.shift))

theorem actual_literal_coarse_native_reference_induction
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (Q:∀n i,LocalStrips T n i θ Cref)(F:∀n i,Fin (T.q n)→ℂ→ℂ)
    (hΦ:∀n i,(Q n i).Φ=(V.W n i).Φ)
    (hChild:∀n i j,(Q n i).childLift j=((V.W n i).g j).T'∘F n i j)
    (hFm:∀n i j,MapsTo (F n i j) (S θ) (S ((V.W n i).childH j)))
    (hFp:∀n i j,∀z∈S θ,F n i j (z+1)=F n i j z+1)
    (hOld:∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=X.cross.G n i j u∘(Q n i).childLift j)
    {l:ℕ}{r Λ Rsize Csize δ ya ye r₀ Rχ:ℝ}
    (BC:ActualSideCombinatorics T.p l b δ)
    (M:ActualSideMetrics hd c T.p l r Λ Rsize Csize δ)
    (hr:1<r)(hΛ:r≤Λ)(hR:0<Rχ)
    (hya:0<ya)(hyae:ya≤ye)(hye:ye<θ)
    (hYa:heightRadius ya=Rχ/Λ)(hYe:heightRadius ye=Rχ)
    (h0a:r₀≤heightRadius ya)(h0e:r₀≤heightRadius ye)
    (χ:∀n,Fin (T.p n)→ℂ≃ₜℂ)
    (hχ:∀n i z,z∉T.K n i → r₀≤‖T.θ n i z‖→χ n i z=T.θ n i z/(Rχ:ℂ))
    (hχM:M.χ=actualCoarseχ T χ l)
    (h:ℕ→ℝ)(hh:∀t,h t∈Ioo 0 θ)(hh0:h 0=ya)(hhl:h l=ye)
    (g:∀n,Fin (T.p (n+l))→ℕ→ℝ→ℂ)
    (hg:∀n v t,t<l→
        let U:=actualNativeDeparture R hK (v.val%T.p (n+t+1)) (n+t)
        let W:=Q (n+t) (T.residue n l v t)
        let a:=actualChildOrdinal T (n+t) (T.residue n l v (t+1))
        FullPath 𝔻 (W.oldLift U.label ((h t:ℂ)*I+U.shift))
          (W.childLift a ((h (t+1):ℂ)*I)) (g n v t))
    (hτ:∀j k,
        let n:=l*j
        let v:=actualPhysicalBlockDescendant T n l k
        M.τ j k=concatenate (ordinaryPx (T.φ n (T.residue n l v 0)) ((h 0:ℂ)*I))
          (fun t=>(Q (n+t) (T.residue n l v t)).Φ∘g n v t) l)
    (Ω:ℕ→ℝ→ℂ)
    (hΩ:∀i<T.p 0,FullPath ({z:ℂ|∀v<T.p 0,1≤‖M.χ 0 v z‖}∩(positivePostcritical d c)ᶜ)
      (actualSideStart hd c δ i) ((M.χ 0 i).symm 1) (Ω i))
    (init:ℕ→ℝ→ℂ)
    (hInit:∀k<T.p 1,Lnd (positivePostcritical d c)ᶜ
      (join (actualSideRecursiveOmega M Ω 0 k) (actualAccessNativeCompletion R hK Q ye 0 k)) (init k)):
    ∀j k,k<T.p (l*j+1)→Lnd (positivePostcritical d c)ᶜ
      (join (actualSideRecursiveOmega M Ω j k) (actualAccessNativeCompletion R hK Q ye (l*j) k))
      (actualLiteralAllAccessRef (δ:=δ) R init (l*j) k):=by
  classical
  let O:=(positivePostcritical d c)ᶜ
  let ω:=actualSideRecursiveOmega M Ω
  let Ref:=actualLiteralAllAccessRef (δ:=δ) R init
  let Comp:=actualAccessNativeCompletion R hK Q ye
  have hΛp:0<Λ:=(zero_lt_one.trans hr).trans_le hΛ
  have hye0:0<ye:=hya.trans_le hyae
  obtain ⟨hω,hStep,_,_⟩:=actual_side_recursive_omega_fields BC M hc.1 hr hΛ Ω hΩ
  have hHeight(k:ℕ):δ≤(d:ℝ)^k*δ:=by
    have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    simpa only[one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hd1) BC.δpos.le
  intro j
  induction j with
  | zero=>intro k hk;simpa only[Nat.mul_zero,Ref,Comp,ω,actualLiteralAllAccessRef,branchedLiteralReference] using hInit k hk
  | succ j ih=>
    intro κ hκ
    let n:=l*j
    let v:=actualPhysicalBlockDescendant T n l κ
    let k:=actualFineBlockAccess T n l κ
    let i:=fun t=>T.residue n l v t
    let aIdx:=fun t=>actualChildOrdinal T (n+t) (i (t+1))
    let U:=fun t=>actualNativeDeparture R hK (k t) (n+t)
    let D:=fun t=>(R (n+t) (k (t+1))).step (i t) (aIdx t)
    let Φ:=fun t=>(Q (n+t) (i t)).Φ
    let G:=fun t=>(D t).G
    let a:=fun t=>(Q (n+t) (i t)).oldLift (U t).label ((h t:ℂ)*I+(U t).shift)
    let βEnd:=fun t=>(Q (n+t) (i t)).childLift (aIdx t) ((h (t+1):ℂ)*I)
    let q:=fun t=>(D t).path
    let tail:=fun t=>actualNativeBlockTail (a t)
    let β:=fun t=>actualCommonStageBridgePath (R (n+t) (k (t+1)))
      ⟨k (t+1)%T.p (n+t+1),Nat.mod_lt _ (T.p_pos _)⟩
    let height:=fun t:ℕ=>((d:ℝ)^(k t)*δ,(0:ℝ))
    let parent:=κ%T.p (n+1)
    have he:l*(j+1)=n+l:=Nat.mul_succ l j
    have hk0:k 0=parent:=actual_fine_block_access_zero T n l κ BC.stride
    have hkl:k l=κ:=actual_fine_block_access_end T n l κ
    have hi0:i 0=actualTowerIndex T n parent:=by
      apply Fin.ext
      change (i 0).val=parent%T.p n
      rw[←hk0]
      exact (actual_fine_block_physical_vertex T n l κ 0 (Nat.zero_le _)).symm
    have hil:i l=actualTowerIndex T (n+l) κ:=by
      apply Fin.ext
      change (i l).val=κ%T.p (n+l)
      rw[←hkl]
      exact (actual_fine_block_physical_vertex T n l κ l le_rfl).symm
    have hPa:parent%T.p n=κ%T.p n:=Nat.mod_mod_of_dvd κ (dvd_mul_right _ _)
    have hParent:parent<T.p (n+1):=Nat.mod_lt _ (T.p_pos _)
    have hNative:=actual_fine_block_native_data R hK Q F hΦ hChild hFm hFp hOld n l κ h hh (g n)
      (fun w t ht=>hg n w t ht)
    have hData:=hNative.1
    have hFine:=hNative.2
    let aE:ℂ:=(Q n (i 0)).oldLift (U 0).label ((ye:ℂ)*I+(U 0).shift)
    have hEa:aE∈𝔻:=(Q n (i 0)).oldMaps (U 0).label
      (add_mem (by simpa[S] using And.intro hye0 hye) (U 0).shift)
    let completion:=Φ 0∘actualNativeBlockTail aE
    have hRadCmp:=actual_calibrated_coarse_rim_radial_completion T n (i 0) (Q n (i 0))
      hya hyae hye hR hΛp hYa hYe h0a (χ n (i 0)) (hχ _ _)
      (hData 0 (Nat.zero_le _)).1 (hData 0 (Nat.zero_le _)).2.1 (U 0).label (U 0).shift
      (by simpa only[a,hh0,Nat.add_zero] using! (hData 0 (Nat.zero_le _)).2.2.2)
      (actual_native_block_tail_full hEa)
    have hRimA:=actual_native_old_rim_projection T n (i 0) (Q n (i 0)) (χ n (i 0)) hR hya
      (hyae.trans_lt hye) h0a (hχ _ _) (U 0).label (U 0).shift
    have hRimE:=actual_native_old_rim_projection T n (i 0) (Q n (i 0)) (χ n (i 0)) hR hye0
      hye h0e (hχ _ _) (U 0).label (U 0).shift
    have hCastA:((heightRadius ya:ℂ)/(Rχ:ℂ))=1/(Λ:ℂ):=by rw[hYa,Complex.ofReal_div];field_simp
    have hCastE:((heightRadius ye:ℂ)/(Rχ:ℂ))=1:=by rw[hYe];field_simp
    rw[hCastA] at hRimA
    rw[hCastE] at hRimE
    have hRimEnd:=actual_native_old_rim_projection T (n+l) (i l) (Q (n+l) (i l)) (χ (n+l) (i l))
      hR hye0 hye h0e (hχ _ _) (U l).label (U l).shift
    rw[hCastE] at hRimEnd
    have hχ0:M.χ j (κ%T.p n)=χ n (i 0):=by
      rw[hχM,hi0]
      simp only[actualCoarseχ,actualTowerIndex,Nat.mod_mod,hPa,n]
    have hχl:M.χ (j+1) (κ%T.p (n+l))=χ (n+l) (i l):=by
      rw[hχM,hil]
      unfold actualCoarseχ
      rw [he]
      simp only [actualTowerIndex,Nat.mod_mod]
    have hωold:= (hω j parent hParent).mono inter_subset_right
    rw[hPa,hχ0] at hωold
    have hωnew:= (hω (j+1) κ hκ).mono inter_subset_right
    rw[he,hχl] at hωnew
    have hRad:=actual_side_parent_radial_safe BC M hr hΛ j (κ%T.p n) (Nat.mod_lt _ (T.p_pos _))
    rw[hχ0] at hRad
    have hτP:=actual_side_tau_safe BC M hr hΛ j κ hκ
    rw[he,hχ0,hχl] at hτP
    have hCompletion:FullPath O ((χ n (i 0)).symm 1) (Φ 0 0) completion:=by
      rw [← hRimE]
      exact
        (actual_native_block_tail_full hEa).compOn (hData 0 (Nat.zero_le _)).1 (hData 0 (Nat.zero_le _)).2.1
    have hComp0:completion=Comp n parent:=by
      dsimp only [completion,Comp,actualAccessNativeCompletion,Φ,aE,U,Nat.add_zero]
      rw [hk0,hi0]
    have hOldRef:=ih parent hParent
    change Lnd O (join (ω j parent) (Comp n parent)) (Ref n parent) at hOldRef
    rw[←hComp0] at hOldRef
    have hH:FullPath O (actualSideStart hd c δ parent) (Φ 0 0) (Ref n parent):=by
      have W:=hωold.cat hCompletion
      have P:=hOldRef.right_path
      refine ⟨P.1,?_,hOldRef.ends.1.symm.trans W.2.2.1,hOldRef.ends.2.symm.trans W.2.2.2⟩
      intro t ht
      by_cases e:t=1
      · rw[e,←hOldRef.ends.2];exact W.2.1 oI
      · exact P.2.1 ⟨ht.1,lt_of_le_of_ne ht.2 e⟩
    have hStep':=hStep j κ hκ
    rw [show M.χ j (κ%T.p (l*j)) = χ n (i 0) from hχ0] at hStep'
    have hTauEq:=hτ j κ
    have hRootProj:Φ 0 (a 0)=ordinaryPx (T.φ n (i 0)) ((h 0:ℂ)*I):=by
      have hS:((h 0:ℂ)*I)∈S θ:=by simpa[S] using hh 0
      simpa only[Φ,a,Nat.add_zero,ordinaryPx_add_int] using! (Q n (i 0)).oldProject (U 0).label _
        (add_mem hS (U 0).shift)
    have hT:=actual_coarse_rank_reference_with_rim_radial hd hc.1 BC.δpos l height (fun t ht=>hHeight (k t))
      Φ G a βEnd (g n v) tail β q
      (fun t ht=>(hData t ht).1) (fun t ht=>(hData t ht).2.1)
      (fun t ht=>(hFine t ht).1) (fun t ht=>(hFine t ht).2.1)
      (fun t ht=>(hFine t ht).2.2.1) (fun t ht=>(hFine t ht).2.2.2.1)
      (fun t ht=>(hFine t ht).2.2.2.2.1) (fun t ht=>(hData t ht).2.2.2)
      (fun t ht=>(hFine t ht).2.2.2.2.2.1) (fun t ht=>(hFine t ht).2.2.2.2.2.2)
      (ωold:=ω j parent) (rad:=physicalChartRadial (χ n (i 0)) Λ)
      (completion:=completion) (H:=Ref n parent) (ωnew:=ω (j+1) κ) (τ:=M.τ j κ)
      (by simpa only[height,hk0,actualSideStart] using hωold)
      (by simpa only[Φ,a,Nat.add_zero,hh0,hRimA] using hRad)
      hCompletion (by simpa only[Φ,tail,a,hh0,Nat.add_zero,completion] using! hRadCmp)
      (by simpa only[height,hk0,actualSideStart] using hH) hOldRef
      (by simpa only[Φ,a,hh0,hhl,Nat.add_zero,hRimA,hRimEnd] using hτP)
      (by rw[hRootProj];exact hTauEq)
      (by simpa only[height,hkl,actualSideStart,Φ,a,hhl,hRimEnd] using hωnew)
      (by simpa only[height,hk0,hkl,actualSideHigh,actualSideParent,n] using hStep')
    have hRestricted:=actual_literal_ref_block_restriction (δ:=δ) R init n l κ BC.stride l le_rfl
    rw [actual_fine_block_access_end] at hRestricted
    dsimp only [Comp,Ref,ω,actualAccessNativeCompletion]
    rw [he,hRestricted]
    dsimp only [Φ,tail,a,U] at hT
    rw [hhl,hkl,hil] at hT
    exact hT

end GeneralMultibrot.ActualNormalizedFilledEnd
