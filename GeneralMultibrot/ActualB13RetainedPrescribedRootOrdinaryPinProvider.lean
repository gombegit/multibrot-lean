/- SOURCE ONLY. Root oldLift is now prescribed BEFORE the metric
selection by one actual ray-anchored normalized ring lift. The
finite root bound is included in Cref; all positive level strips,
native shifts and actual B10 bounds remain IDENTICAL to the
retained full ordinary pin provider. No fresh base-ring lift
choice can sever the actual registered root access. -/
module
public import GeneralMultibrot.ActualB8PhaseData
public import GeneralMultibrot.ActualB13OrdinaryHalfRingExactPin
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualPhaseAFlowerGrowth
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 8000000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_tower_local_strips_retaining_prescribed_root_pin {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B m H C Cx:ℝ}
    (T:Tower hd c b B)(hB:0<B)(hc:c∈RepellingInfinite d)
    (hm:0<m)(hH:0<H)(hC:0≤C)(hCx:0≤Cx)
    {Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    (W:∀n i,B8PhaseData T n i m H C)(X:B8CrossData W Cx)
    (g₀:∀i:Fin (T.p 0),ℂ→ℂ)
    (hg₀d:∀i,DifferentiableOn ℂ (g₀ i) (S (W 0 i).A.h))
    (hg₀m:∀i,MapsTo (g₀ i) (S (W 0 i).A.h) 𝔻)
    (hg₀p:∀i,∀z∈S (W 0 i).A.h,(W 0 i).p (g₀ i z)=(W 0 i).R.P z):
    ∃θ Cref:ℝ,0<θ∧0≤Cref∧
      ∃Q:∀n i,LocalStrips T n i θ Cref,
      ∃L:∀n,Fin (T.p n)→ℂ→ℂ,
      ∃F:∀n i,Fin (T.q n)→ℂ→ℂ,
      ∃k:∀n i,Fin (T.q n)→ℤ,
      (∀n i,(Q n i).Φ=(W n i).Φ)∧
      (∀n i j,(Q n i).childLift j=((W n i).g j).T'∘F n i j)∧
      (∀n i j,MapsTo (F n i j) (S θ) (S ((W n i).childH j)))∧
      (∀n i j,∀z∈S θ,F n i j (z+1)=F n i j z+1)∧
      (∀n i,DifferentiableOn ℂ (L n i) (S θ))∧
      (∀n i,MapsTo (L n i) (S θ) (S ((W n i).A.h/2)))∧
      (∀n i,∀z∈S θ,(W n i).A.P (L n i z)=ordinaryPx (W n i).A.φ z)∧
      (∀n i,∀a>0,∃r>0,∀z∈S θ,z.im<r→(L n i z).im<a)∧
      (∀n i j,∀z∈S θ,(W n i).p ((Q n i).oldLift j z)=
        (W n i).D.ψ ((W n i).A.J (annularExp (-I*L n i z))))∧
      (∀n i,∀z∈S θ,L n i (z+1)=L n i z+1)∧
      (∀n i j,∀z∈S θ,(X.τ n i j).T (F n i j z)=L (n+1) (T.child n i j) (z+(k n i j:ℂ)))∧
      (∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=
        X.G n i j u∘(Q n i).childLift j)∧
      (∀i j,(Q 0 i).oldLift j=g₀ i ∘ L 0 i):=by
  classical
  obtain ⟨ε,hε,hAccess⟩:=actual_uniform_calibrated_child_ordinary_access hm hH hC
  obtain ⟨s,θ₀,hs,hsε,hsB,hθ₀,hL⟩:=actual_tower_uniform_ordinary_strips T hB hc hLs0 hLs hε
  obtain ⟨θ₁,hθ₁,hParent⟩:=actual_tower_ordinary_parent_low T hB hc hLs0 hLs hs hsB
  let θ:=min θ₀ θ₁
  have hθ:0<θ:=lt_min hθ₀ hθ₁
  have hSub₀:S θ⊆S θ₀:=S_mono (min_le_left _ _)
  have hSub₁:S θ⊆S θ₁:=S_mono (min_le_right _ _)
  choose L hLd hLm hLproj hLper using hL
  have hLlow:∀n i,∀a>0,∃r>0,∀z∈S θ,z.im<r→(L n i z).im<a:=by
    intro n i a ha
    obtain ⟨r,hr,hR⟩:=actual_tower_ordinary_lift_low T hB hc hLs0 hLs hs hsB n i
      ((hLm n i).mono_left hSub₀) (fun z hz=>hLproj n i z (hSub₀ hz)) a ha
    exact ⟨r,hr,hR⟩
  have hHalf:∀n i,s<(W n i).A.h/2:=by
    intro n i
    rw[(W n i).phyH]
    have H':=T.height_lower hB hc n i
    rw[show (1/(2*B):ℝ)=1/B/2 by ring] at hsB
    linarith
  obtain ⟨C₀,hC₀,hChoose⟩:=hAccess θ hθ
  have hFs:∀n i (j:Fin (T.q n)),
      ∃F:ℂ→ℂ,∃k:ℤ,DifferentiableOn ℂ F (S θ)∧MapsTo F (S θ) (S ((W n i).childH j))∧
        (∀z∈S θ,F (z+1)=F z+1)∧
        (∀a>0,∃r>0,∀z∈S θ,z.im<r→(F z).im<a)∧
        (∀z∈S θ,(X.τ n i j).T (F z)=L (n+1) (T.child n i j) (z+(k:ℂ)))∧
        dd 0 (((W n i).g j).T' (F ((θ/2:ℝ)*I)))≤C₀:=by
    intro n i j
    let A:=W n i
    let N:=W (n+1) (T.child n i j)
    have hReg:=actual_normalized_filled_projection_regular A.A A.D
    have hτn:=actual_end_transport_regular (A.childEnd j).af N.A.U.af
      (A.Ω_open hc) (hReg.1.mono sdiff_subset) (fun z hz=>hReg.2 z hz.1) (X.τ n i j)
    obtain ⟨w,hw,hwi,hwC⟩:=A.hNear j
    obtain ⟨F,k,hFd,hFm,hFp,hFlow,hEq,hNear⟩:=hChoose (A.hHeight j).1 (A.hHeight j).2
      (X.τ n i j) hτn ((hLd _ _).mono hSub₀)
      (((hLm _ _).mono_left hSub₀).mono_right (S_mono hsε.le))
      (fun z hz=>hLper _ _ z (hSub₀ hz)) (hLlow _ _)
      (A.g j).diff' (A.g j).maps' hw hwi hwC
    exact ⟨F,k,hFd,hFm,hFp,hFlow,hEq,hNear⟩
  choose F k hFd hFm hFp hFlow hEq hNear using hFs
  let child:∀n i,Fin (T.q n)→ℂ→ℂ:=fun n i j z=>((W n i).g j).T' (F n i j z)
  have hChildD:∀n i j,DifferentiableOn ℂ (child n i j) (S θ):=fun n i j=>
    ((W n i).g j).diff'.comp (hFd n i j) (hFm n i j)
  have hChildM:∀n i j,MapsTo (child n i j) (S θ) 𝔻:=fun n i j=>
    ((W n i).g j).maps'.comp (hFm n i j)
  have hShiftProj:∀n i j,∀z∈S θ,(W (n+1) (T.child n i j)).A.P ((X.τ n i j).T (F n i j z))=
      ordinaryPx (T.φ (n+1) (T.child n i j)) z:=by
    intro n i j z hz
    rw[hEq n i j z hz,(W (n+1) (T.child n i j)).phyP,
      hLproj _ _ _ (hSub₀ (add_mem hz (k n i j))),ordinaryPx_add_int]
  have hChildProj:∀n i j,∀z∈S θ,(W n i).Φ (child n i j z)=
      ordinaryPx (T.φ (n+1) (T.child n i j)) z:=by
    intro n i j z hz
    change (W n i).σ ((W n i).p (((W n i).g j).T' (F n i j z)))=_
    rw[(W n i).child_proj j _ (hFm n i j hz),←(X.τ n i j).c _ (hFm n i j hz)]
    exact hShiftProj n i j z hz
  have hChildOwn:∀n i j,∀z∈S θ,(W n i).p (child n i j z)∈
      Lower (W n i).X (W n i).R.P ((W n i).A.h/2):=by
    intro n i j
    let A:=W n i
    let U:=Lower A.X A.R.P (A.A.h/2)
    obtain ⟨hU,hXU,_⟩:=actual_ring_lower_open isOpen_ball A.X_D A.R (half_pos A.A.U.af.h_pos)
      (by rw[A.hR];linarith [A.A.U.af.h_pos])
    obtain ⟨a,ha,hA⟩:=(A.childEnd j).af.low U (hU.mem_nhdsSet.2 ((A.Z_X hc j).trans hXU))
    obtain ⟨δ,hδ,hFlow'⟩:=hFlow n i j a ha
    let z₀:ℂ:=(min θ δ/2:ℝ)*I
    have hZP:0<min θ δ/2:=half_pos (lt_min hθ hδ)
    have hZT:min θ δ/2<θ:=by have H:=min_le_left θ δ;linarith
    have hZD:min θ δ/2<δ:=by have H:=min_le_right θ δ;linarith
    have hz₀:z₀∈S θ:=by simp[z₀,S,hZP,hZT]
    have hz₀':z₀.im<δ:=by simpa[z₀] using hZD
    have hBase:A.p (child n i j z₀)∈U:=by
      change A.p ((A.g j).T' (F n i j z₀))∈U
      rw[A.child_proj j _ (hFm n i j hz₀)]
      exact hA _ (hFm n i j hz₀) (hFlow' _ hz₀ hz₀')
    exact actual_own_ring_lift_persistence A.A A.D A.R A.hR A.hProj A.hCap (T.domain_off n i)
      A.hHalfFib (convex_S θ).isPreconnected
      (A.cover.diff.continuousOn.comp (hChildD n i j).continuousOn (hChildM n i j))
      ((A.cover.maps.mono_right sdiff_subset).comp (hChildM n i j))
      (fun z hz=>by
        change A.Φ (child n i j z)∈_
        rw[hChildProj n i j z hz,A.phyP]
        exact Lower.mono (hHalf n i).le ((hParent n i z (hSub₁ hz)).2 j)) hz₀ hBase
  let w:ℂ:=(θ/2:ℝ)*I
  have hw:w∈S θ:=by simp[w,S,hθ]
  have hLsH:∀n i,MapsTo (L n i) (S θ) (S ((W n i).A.h/2)):=
    fun n i=>((hLm n i).mono_left hSub₀).mono_right (S_mono (hHalf n i).le)
  have hLsFull:∀n i,MapsTo (L n i) (S θ) (S (W n i).A.h):=
    fun n i=>(hLsH n i).mono_right (S_mono (by linarith [(W n i).A.U.af.h_pos]))
  let Cbase:=∑i:Fin (T.p 0),dd 0 (g₀ i (L 0 i w))
  have hCB:0≤Cbase:=Finset.sum_nonneg (fun i _=>dd_nonneg (by simp) (mem_ball_zero_iff.1 (hg₀m i (hLsFull 0 i hw))))
  let Cref:=C₀+Cx+Cbase
  have hCref:0≤Cref:=by dsimp[Cref];linarith
  have hPair:∀n (v:Fin (T.p (n+1))),∃i:Fin (T.p n),∃j:Fin (T.q n),T.child n i j=v:=
    fun n v=>childPhase_surjective_pair v
  choose parent phase hParentPhase using hPair
  have hPairExact:∀n i j,parent n (T.child n i j)=i∧phase n (T.child n i j)=j:=by
    intro n i j
    have he:=hParentPhase n (T.child n i j)
    have hI:parent n (T.child n i j)=i:=by
      apply Fin.ext
      have hM:=congrArg (fun v:Fin (T.p (n+1))=>v.val%(T.p n)) he
      change (childPhase (parent n (T.child n i j)) (phase n (T.child n i j))).val%(T.p n) = (childPhase i j).val%(T.p n) at hM
      simpa only[childPhase_mod_parent] using hM
    refine ⟨hI,?_⟩
    rw[hI] at he
    exact childPhase_injective i he
  let old:∀n,Fin (T.p n)→Fin (T.q n)→ℂ→ℂ
    | 0,i,_,z=>g₀ i (L 0 i z)
    | n+1,v,u,z=>X.G n (parent n v) (phase n v) u (child n (parent n v) (phase n v) z)
  have hOldEq:∀n i j,old (n+1) (T.child n i j)=
      (fun u z=>X.G n i j u (child n i j z)):=by
    intro n i j
    obtain ⟨hi,hj⟩:=hPairExact n i j
    change (fun u z=>X.G n (parent n (T.child n i j)) (phase n (T.child n i j)) u
      (child n (parent n (T.child n i j)) (phase n (T.child n i j)) z))=_
    rw[hi,hj]
  have hOld:∀n i,
      (∀j,DifferentiableOn ℂ (old n i j) (S θ))∧(∀j,MapsTo (old n i j) (S θ) 𝔻)∧
      (∀j,∀z∈S θ,(W n i).Φ (old n i j z)=ordinaryPx (T.φ n i) z)∧
      (∀j,dd 0 (old n i j w)≤Cref)∧
      (∀j,∀z∈S θ,(W n i).p (old n i j z)∈Lower (W n i).X (W n i).R.P ((W n i).A.h/2)):=by
    intro n
    cases n with
    | zero =>
      intro i
      let A:=W 0 i
      refine ⟨fun _=>(hg₀d i).comp ((hLd 0 i).mono hSub₀) (hLsFull 0 i),
        fun _=>(hg₀m i).comp (hLsFull 0 i),?_,?_,?_⟩
      · intro j z hz
        change A.σ (A.p (g₀ i (L 0 i z)))=_
        rw[hg₀p i _ (hLsFull 0 i hz)]
        change A.A.Q (A.D.φ (A.R.P (L 0 i z)))=_
        rw[A.hProj _ (by rw[A.hR];exact hLsFull 0 i hz),A.phyP,hLproj 0 i z (hSub₀ hz)]
      · intro j
        have HH:dd 0 (g₀ i (L 0 i w))≤Cbase:=Finset.single_le_sum
          (fun t _=>dd_nonneg (by simp) (mem_ball_zero_iff.1 (hg₀m t (hLsFull 0 t hw)))) (Finset.mem_univ i)
        exact HH.trans (by dsimp[Cref];linarith)
      · intro j z hz
        change A.p (g₀ i (L 0 i z))∈Lower A.X A.R.P (A.A.h/2)
        rw[hg₀p i _ (hLsFull 0 i hz)]
        exact Or.inr (mem_image_of_mem _ (hLsH 0 i hz))
    | succ n =>
      intro v
      obtain ⟨i,j,rfl⟩:=childPhase_surjective_pair v
      let A:=W (n+1) (T.child n i j)
      rw[hOldEq n i j]
      let g:=fun t z=>X.G n i j t (child n i j z)
      have hgd:∀t,DifferentiableOn ℂ (g t) (S θ):=fun t=>
        (X.hGd n i j t).comp (hChildD n i j) (hChildM n i j)
      have hgm:∀t,MapsTo (g t) (S θ) 𝔻:=fun t=>(X.hGm n i j t).comp (hChildM n i j)
      have hSheet:∀t,∀z∈S θ,A.p (g t z)=A.R.P (L (n+1) (T.child n i j) (z+(k n i j:ℂ))) :=by
        intro t z hz
        change A.p (X.G n i j t (((W n i).g j).T' (F n i j z)))=_
        rw[X.hSheet n i j t _ (hFm n i j hz),hEq n i j z hz]
      refine ⟨hgd,hgm,?_,?_,?_⟩
      · intro t z hz
        change A.σ (A.p (g t z))=_
        rw[hSheet t z hz]
        change A.A.Q (A.D.φ (A.R.P (L (n+1) (T.child n i j) (z+(k n i j:ℂ)))))=_
        rw[A.hProj _ (by rw[A.hR];exact hLsFull _ _ (add_mem hz _))]
        rw[←hEq n i j z hz]
        exact hShiftProj n i j z hz
      · intro t
        have h₀:‖(0:ℂ)‖<1:=by simp
        have h₁:=mem_ball_zero_iff.1 (hChildM n i j hw)
        have h₂:=mem_ball_zero_iff.1 ((X.hGm n i j t) (mem_ball_self one_pos))
        have h₃:=mem_ball_zero_iff.1 ((hgm t) hw)
        have HH:=dd_tri h₀ h₂ h₃
        have H':=dd_map (X.hGd n i j t) (X.hGm n i j t) h₀ h₁
        have H₄:=X.hGnear n i j t
        have H₅:=hNear n i j
        change dd 0 (g t w)≤Cref
        dsimp[g,Cref] at *
        linarith
      · intro t z hz
        rw[hSheet t z hz]
        exact Or.inr (mem_image_of_mem _ (hLsH _ _ (add_mem hz _)))
  let hBuild:∀n i,{Q:LocalStrips T n i θ Cref //
      Q.Φ=(W n i).Φ∧Q.oldLift=old n i∧Q.childLift=child n i}:=by
    intro n i
    let A:=W n i
    obtain ⟨hgd,hgm,hgp,hgn,hgo⟩:=hOld n i
    refine ⟨⟨A.A,A.phyP,A.phyH,A.phyφ,A.phyθ,A.b0,A.hb0,A.D,A.p,A.cover,
      old n i,child n i,hgd,hChildD n i,hgm,hChildM n i,hgp,hChildProj n i,hgn,
      (fun j=>(hNear n i j).trans (by dsimp[Cref];linarith)),?_,?_⟩,rfl,rfl,rfl⟩
    · intro j z hz
      exact A.literal_ring_mem (by linarith [A.A.U.af.h_pos]) (hgo j z hz)
    · intro j z hz
      exact A.literal_ring_mem (by linarith [A.A.U.af.h_pos]) (hChildOwn n i j z hz)
  let Q:∀n i,LocalStrips T n i θ Cref:=fun n i=>(hBuild n i).val
  have hQΦ:∀n i,(Q n i).Φ=(W n i).Φ:=fun n i=>(hBuild n i).property.1
  have hQOld:∀n i,(Q n i).oldLift=old n i:=fun n i=>(hBuild n i).property.2.1
  have hQChild:∀n i,(Q n i).childLift=child n i:=fun n i=>(hBuild n i).property.2.2
  have hLP:∀n i,∀z∈S θ,(W n i).A.P (L n i z)=ordinaryPx (W n i).A.φ z:=by
    intro n i z hz
    rw[(W n i).phyP,(W n i).phyφ]
    exact hLproj n i z (hSub₀ hz)
  have hPin:∀n i j,∀z∈S θ,(W n i).p ((Q n i).oldLift j z)=
        (W n i).D.ψ ((W n i).A.J (annularExp (-I*L n i z))) :=by
    intro n i j z hz
    have H:=actual_oldLift_normalized_ordinary_half_ring_pin (Q n i)
      (L:=L n i) (hLsH n i) (fun z hz=>by
        change (W n i).A.P (L n i z)=ordinaryPx (T.φ n i) z
        rw[←(W n i).phyφ]
        exact hLP n i z hz) j hz
    exact H
  refine ⟨θ,Cref,hθ,hCref,Q,L,F,k,hQΦ,?_,hFm,hFp,
    (fun n i=>(hLd n i).mono hSub₀),hLsH,hLP,hLlow,hPin,
    (fun n i z hz=>hLper n i z (hSub₀ hz)),hEq,?_,?_⟩
  · intro n i j
    rw[hQChild n i] <;> rfl
  · intro n i j u
    rw[hQOld (n+1) (T.child n i j),hQChild n i,hOldEq n i j] <;> rfl
  · intro i j
    rw[hQOld 0 i] <;> rfl

end GeneralMultibrot.ActualPhaseAB10
