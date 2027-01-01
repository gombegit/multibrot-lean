/- The genuine shielded primitive principal return step preserves
membership of landed periodic limit angles.  The old physical fill
membership is retained as the induction hypothesis; the new fill
conclusion uses finite actual lifted rays, not Kiwi's singleton
impression. -/
module
public import GeneralMultibrot.ActualPrimitiveFilteredModelPairExtract
public import GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
public import GeneralMultibrot.ActualPrimitiveSmallCap

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualPairedRelativePuzzleMarking
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.ActualPrimitiveIntrinsicPairSeparator GeneralMultibrot.ActualPrimitiveFilteredModelPairExtract
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualCompactRayGraphPairCriterion GeneralMultibrot.RepellingAccessibility GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualLandingPhasePeriod
namespace GeneralMultibrot.ActualPrimitiveStepPeriodicEndpoint
set_option maxHeartbeats 2600000

theorem actual_periodic_eventually_fixed_is_fixed_point {α:Type*}(f:α→α){s j:ℕ}
    (hs:0<s){x y:α}(hy:f^[s] y=y)(hx:f x=x)(he:f^[j] y=x):y=x:=by
  have hY(k:ℕ):(f^[s])^[k] y=y:=by
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iterate_succ_apply',ih,hy]
  have hX(k:ℕ):f^[k] x=x:=by
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iterate_succ_apply',ih,hx]
  have hle:j≤s*j:=by simpa using Nat.mul_le_mul_right j (show 1≤s by omega)
  have hJ:s*j=(s*j-j)+j:=by omega
  calc
    y = (f^[s])^[j] y := (hY j).symm
    _ = f^[s*j] y := by rw [iterate_mul]
    _ = x := by rw [hJ,iterate_add_apply,he,hX]

theorem actual_shielded_primitive_step_bad_periodic_landing {d n s k r:ℕ}(hd:2≤d)
    (hs:0<s)(hr:0<r){a b x y w u:ℂ}(ha:a∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}{Ca:ModelChart S.base.left}{Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y (k+1+s))
    (hFix:ExactPeriodicPoint d Ca.a (Ca.J x) 1)
    {R:ℝ}(hR:0<R)
    (hShield:Disjoint (closure (centralPiece hd Ca.a (Ca.J x) R (k+1)))
      (completeRaySet hd Ca.a (pulledPhases d k (actualLandedPhases d hd Ca.a (Ca.J x)))))
    (N:LittleReturn d Ca.a s)
    (hU:N.U=centralPiece hd Ca.a (Ca.J x) R (k+1+s))
    {K E:Set ℂ}(hK:K⊆littleFill S.base.left.L)(h0:(0:ℂ)∈K)
    (hImg:Ca.J '' K=littleFill N)
    (hwOld:w∈littleFill S.base.left.L)
    (hwFix:((criticalIter d a)^[n*r]) w=w)
    (hqNot:Ca.J w∉N.U)
    (hE:∀v∈E,‖v‖=1)
    (hEK:∀v∈E,∃z∈K,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>]0) (𝓝 z))
    (hu:u∈closure E)(hLand:Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 w)):False:=by
  classical
  letI:Fintype M.X:=M.Fin.fintype
  let g:=criticalIter d Ca.a
  let q:=Ca.J w
  let m:=k+1+s
  let H:=R/(d:ℝ)^m
  have hH:0<H:=by dsimp [H];positivity
  have hSub:littleFill S.base.left.L⊆S.base.left.L.V:=
    (littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  have hqG:q∈filledJuliaSet d Ca.a:=Ca.Img ▸ mem_image_of_mem _ hwOld
  have hqFix:g^[r] q=q:=by
    have e:=actual_old_fill_iterate_conjugacy Ca hwOld r
    rw [←iterate_mul,hwFix] at e
    exact e.symm
  have hKUi(z:ℂ)(hz:z∈K):Ca.J z∈N.U:=
    littleFill_subset_U N (hImg ▸ mem_image_of_mem Ca.J hz)
  have h0U:(0:ℂ)∈N.U:=by simpa [Ca.J0] using hKUi 0 h0
  have h0P:(0:ℂ)∈puzzleRegion hd Ca.a (range M.qa) H:=by
    rw [M.qaRange]
    exact connectedComponentIn_subset _ _ (hU ▸ h0U)
  have hNot:q∉connectedComponentIn (puzzleRegion hd Ca.a (range M.qa) H) 0:=by
    rw [M.qaRange]
    change q ∉ centralPiece hd Ca.a (Ca.J x) R (k+1+s)
    rwa [←hU]
  have hDelete(i:M.X)(hi:Ca.J (M.za i)=q):
      q∉closure (connectedComponentIn (puzzleRegion hd Ca.a (range M.qa) H) 0):=by
    have hZi:g^[m] (Ca.J (M.za i))=Ca.J x:=by
      have e:=actual_old_fill_iterate_conjugacy Ca (M.zaK i) m
      rw [M.zaRet i] at e
      exact e.symm
    rw [hi] at hZi
    have he:q=Ca.J x:=actual_periodic_eventually_fixed_is_fixed_point g hr hqFix
      (by simpa only [g,orbitPoint,iterate_one] using hFix.periodic.2) hZi
    have hθ:∃v∈actualLandedPhases d hd Ca.a (Ca.J x),True:=by
      obtain ⟨v,hv,_,hL⟩:=repelling_periodic_ray_accessible hd one_pos
        (globalChart d hd) Ca.ha.1 hFix.periodic.2 (Ca.ha.2.1 _ 1 hFix.periodic)
      exact ⟨v,⟨hv,hL⟩,trivial⟩
    obtain ⟨v,hv,_⟩:=hθ
    have hFw:MapsTo (fun u:ℂ=>u^d) (actualLandedPhases d hd Ca.a (Ca.J x))
        (actualLandedPhases d hd Ca.a (Ca.J x)):=by
      intro v hv
      have h:=image_ray_lands hd (globalChart d hd) Ca.ha.1 hv.1 1 hv.2
      rw [pow_one,hFix.periodic.2] at h
      exact ⟨by simp [norm_pow,hv.1],h⟩
    have hVk:∀j:ℕ,v^(d^j)∈actualLandedPhases d hd Ca.a (Ca.J x):=by
      intro j;induction j with
      | zero=>simpa using hv
      | succ j ih=>rw [pow_succ,pow_mul];exact hFw ih
    have hCut:Ca.J x∈completeRaySet hd Ca.a
        (pulledPhases d k (actualLandedPhases d hd Ca.a (Ca.J x))):=
      ⟨v,⟨hv.1,hVk k⟩,Or.inr hv.2⟩
    intro hCl
    have hCl':q∈closure (centralPiece hd Ca.a (Ca.J x) R (k+1+s)):=by
      simpa only [M.qaRange,centralPiece,m,H] using hCl
    have hMono:=actual_fixed_central_piece_antitone hd Ca.ha.1 hFix hR (show k+1≤k+1+s by omega)
    exact disjoint_left.1 hShield (he ▸ closure_mono hMono hCl') hCut
  obtain ⟨i,j,hij,hIJ,hIne,hOut,hIn⟩:=actual_pair_separates_after_deleting_one_star
    hd Ca.ha.1 hqG M.qa (fun i=>Ca.J (M.za i)) M.qaUnit M.qaInj M.qaLand
    (fun i=>by obtain ⟨j,hji,he⟩:=M.two i;exact ⟨j,hji,congrArg Ca.J he⟩)
    hH h0P hDelete hNot
  have hStar:M.za i=M.za j:=Ca.Ji (hSub (M.zaK i)) (hSub (M.zaK j)) hIJ
  have hwAv:w≠M.za i:=fun e=>hIne (congrArg Ca.J e.symm)
  have hInside:∀z∈K,Ca.J z∈connectedComponentIn
      (pairCompact hd Ca.a (M.qa i) (M.qa j) (Ca.J (M.za i)))ᶜ 0:=by
    intro z hz
    exact hIn _ (Ca.Img ▸ mem_image_of_mem _ (hK hz)) (by
      rw [M.qaRange]
      change Ca.J z ∈ centralPiece hd Ca.a (Ca.J x) R (k+1+s)
      rw [←hU];exact hKUi z hz)
  have hAvoid:∀z∈K,z≠M.za i:=by
    intro z hz e
    have hh:=connectedComponentIn_subset _ _ (hInside z hz)
    apply hh
    rw [e]
    exact Or.inr (Or.inl (stub_landing_mem hd Ca.a (M.qa i) (Ca.J (M.za i))))
  exact actual_intrinsic_matched_pair_excludes_landing hd ha M hij hStar hK h0 hwOld
    hAvoid hwAv hInside hOut hE hEK hu hLand

/-- Strong induction interface: any positive absolute periodicity,
with the same literal actual child inherited from the model. -/
theorem actual_shielded_primitive_step_periodic_angle_landing {d n s k p:ℕ}(hd:2≤d)
    (hs:0<s)(hp:0<p){a b x y w u:ℂ}(ha:a∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}{Ca:ModelChart S.base.left}{Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y (k+1+s))
    (hFix:ExactPeriodicPoint d Ca.a (Ca.J x) 1)
    {R:ℝ}(hR:0<R)
    (hShield:Disjoint (closure (centralPiece hd Ca.a (Ca.J x) R (k+1)))
      (completeRaySet hd Ca.a (pulledPhases d k (actualLandedPhases d hd Ca.a (Ca.J x)))))
    (N:LittleReturn d Ca.a s)
    (hU:N.U=centralPiece hd Ca.a (Ca.J x) R (k+1+s))
    (T:TrackedReturn d hd a (n*s))
    (hK:littleFill T.L⊆littleFill S.base.left.L)
    (hImg:Ca.J '' littleFill T.L=littleFill N)
    (hwOld:w∈littleFill S.base.left.L)
    (hwFix:((criticalIter d a)^[p]) w=w)
    {E:Set ℂ}(hE:∀v∈E,‖v‖=1)
    (hEK:∀v∈E,∃z∈littleFill T.L,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>]0) (𝓝 z))
    (hu:u∈closure E)(hLand:Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 w)):
    w∈littleFill T.L:=by
  let f:=criticalIter d a
  let F:=f^[n]
  let g:=criticalIter d Ca.a
  have hSub:littleFill S.base.left.L⊆S.base.left.L.V:=
    (littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  by_contra hw
  have hq:Ca.J w∉littleFill N:=by
    intro h
    obtain ⟨z,hz,he⟩:Ca.J w∈Ca.J '' littleFill T.L:=hImg.symm ▸ h
    exact hw ((Ca.Ji (hSub (hK hz)) (hSub hwOld) he) ▸ hz)
  change ¬∀j:ℕ,(g^[s])^[j] (Ca.J w)∈N.U at hq
  push_neg at hq
  obtain ⟨j,hj⟩:=hq
  let l:=n*s*j
  let w':=f^[l] w
  let u':=u^(d^l)
  let E':=(fun v:ℂ=>v^(d^l)) '' E
  have hw'Old:w'∈littleFill S.base.left.L:=by
    dsimp [w',l]
    rw [Nat.mul_assoc,iterate_mul]
    exact (show MapsTo F (littleFill S.base.left.L) (littleFill S.base.left.L)
      from fun _ hz=>littleFill_return_invariant _ hz).iterate (s*j) hwOld
  have hJ:Ca.J w'=(g^[s])^[j] (Ca.J w):=by
    dsimp [w',l]
    rw [Nat.mul_assoc,iterate_mul,actual_old_fill_iterate_conjugacy Ca hwOld (s*j),iterate_mul]
  have hFixedP(k:ℕ):(f^[p])^[k] w=w:=by
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iterate_succ_apply',ih,hwFix]
  have hFixedNP:f^[n*p] w=w:=by rw [Nat.mul_comm,iterate_mul];exact hFixedP n
  have hw'Fix:f^[n*p] w'=w':=by
    dsimp [w']
    rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply,hFixedNP]
  have hu1:‖u‖=1:=closure_minimal (show E⊆{v:ℂ|‖v‖=1} from hE)
    (isClosed_eq continuous_norm continuous_const) hu
  have hE':∀v∈E',‖v‖=1:=by rintro _ ⟨v,hv,rfl⟩;simp [norm_pow,hE v hv]
  have hEK':∀v∈E',∃z∈littleFill T.L,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>]0) (𝓝 z):=by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨z,hz,hzL⟩:=hEK v hv
    refine ⟨f^[l] z,?_,image_ray_lands hd (globalChart d hd) ha.1 (hE v hv) l hzL⟩
    dsimp [l];rw [iterate_mul]
    exact (show MapsTo (f^[n*s]) (littleFill T.L) (littleFill T.L)
      from fun _ hv=>littleFill_return_invariant T.L hv).iterate j hz
  have hu':u'∈closure E':=image_closure_subset_closure_image
    (continuous_id.pow _) (mem_image_of_mem _ hu)
  exact actual_shielded_primitive_step_bad_periodic_landing hd hs hp ha M hFix hR hShield
    N hU hK T.h0 hImg hw'Old hw'Fix (by rw [hJ];exact hj) hE' hEK' hu'
    (image_ray_lands hd (globalChart d hd) ha.1 hu1 l hLand)

end GeneralMultibrot.ActualPrimitiveStepPeriodicEndpoint
