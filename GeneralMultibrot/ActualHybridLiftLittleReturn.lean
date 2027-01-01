/-
Lift a genuine smaller model polynomial-like return through a real
open old hybrid conjugacy, obtaining a true original polynomial
iterate restriction. The hypothesis that all finitely many model
intermediate images remain inside the old chart is explicit and
will be supplied by the arbitrarily small positive Green cap.
-/
module
public import GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
public import GeneralMultibrot.ActualMarkedLittleReturn
public import GeneralMultibrot.ActualPreimageFullness
public import GeneralMultibrot.ActualSectorSimplyConnected

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualMarkedLittleReturn GeneralMultibrot.LittleCycleFullness
namespace GeneralMultibrot.ActualHybridLiftLittleReturn
set_option maxHeartbeats 3500000

/-- The true open hybrid chart is a genuine open partial homeomorphism
from the old target onto its actual image, with no analytic assumption
on J itself. -/
theorem exists_hybrid_open_partial_chart {d n:ℕ} {c:ℂ} (L:LittleReturn d c n)
    {J:ℂ→ℂ} (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W)):
    ∃e:OpenPartialHomeomorph ℂ ℂ,e.source=L.V∧e.target=J '' L.V∧∀z:ℂ,e z=J z:=by
  let P:=hJi.toPartialEquiv J L.V
  have hOp:IsOpenMap (L.V.domRestrict J):=by
    intro W hW
    obtain ⟨W',hW',rfl⟩:=isOpen_induced_iff.mp hW
    rw [image_domRestrict]
    exact hOpen _ (hW'.inter L.Vopen) inter_subset_right
  let e:=OpenPartialHomeomorph.ofContinuousOpenRestrict P hJc hOp L.Vopen
  exact ⟨e,rfl,rfl,fun z=>rfl⟩

/-- Pull back a true model little return through the actual old hybrid
chart. The resulting true global iterate has exact period product
n*m, compactly nested actual domains, sole critical point and true
filled set equal to the lifted model little fill. Every true earlier
critical step is excluded. It is a genuine nested little return. -/
theorem actual_lift_model_little_return {d n m:ℕ} (hd:2≤d) (hn:0<n) (hm:0<m)
    {c a:ℂ} (L:LittleReturn d c n) (N:LittleReturn d a m)
    {J:ℂ→ℂ} {V0:Set ℂ} (hVo:IsOpen V0) (hV0U:V0⊆L.U) (hOld0:(0:ℂ)∈V0)
    (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V) (hJ0:J 0=0)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W))
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hSkipOld:∀z∈L.U,∀i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (hNU:N.U=connectedComponentIn (((criticalIter d a)^[m]) ⁻¹' N.V) 0)
    (hN0:(0:ℂ)∈littleFill N)
    (hNConn:IsPreconnected N.V) (hNB:Bornology.IsBounded N.V) (hNFull:IsPreconnected N.Vᶜ)
    (hNSkip:∀z∈N.U,∀i:ℕ,0 < i → i < m → (criticalIter d a)^[i] z≠0)
    (hModelCap:∀j≤m,((criticalIter d a)^[j]) '' N.V⊆J '' V0):
    ∃ Lnew:LittleReturn d c (n*m),
      Lnew.U⊆V0∧Lnew.V⊆V0∧
      J '' Lnew.U=N.U∧J '' Lnew.V=N.V∧
      Lnew.U=connectedComponentIn (((criticalIter d c)^[n*m]) ⁻¹' Lnew.V) 0∧
      IsPreconnected Lnew.V∧Bornology.IsBounded Lnew.V∧IsPreconnected Lnew.Vᶜ∧
      (∀z∈Lnew.U,∀i:ℕ,0 < i → i < n*m → (criticalIter d c)^[i] z≠0)∧
      (0:ℂ)∈littleFill Lnew∧littleFill Lnew⊆littleFill L∧
      J '' littleFill Lnew=littleFill N:=by
  classical
  let f:=criticalIter d c
  let F:=f^[n]
  let G:=F^[m]
  let g:=criticalIter d a
  obtain ⟨e,heS,heT,heJ⟩:=exists_hybrid_open_partial_chart L hJc hJi hOpen
  let U:=e.symm '' N.U
  let V:=e.symm '' N.V
  have hOldUV:L.U⊆L.V:=subset_closure.trans L.closureIn
  have hOldV:V0⊆L.V:=hV0U.trans hOldUV
  have hNUV:N.U⊆N.V:=subset_closure.trans N.closureIn
  have hNV:N.V⊆J '' V0:=by simpa only [iterate_zero,id_eq,image_id] using hModelCap 0 (Nat.zero_le m)
  have hNVt:N.V⊆e.target:=by rw [heT];exact hNV.trans (image_mono hOldV)
  have hNUt:N.U⊆e.target:=hNUV.trans hNVt
  have hV0:V⊆V0:=by
    rintro z ⟨w,hw,rfl⟩
    obtain ⟨x,hx,rfl⟩:=hNV hw
    have hxS:x∈e.source:=heS.symm ▸ hOldV hx
    rw [←heJ x,e.left_inv hxS]
    exact hx
  have hUV:U⊆V:=image_mono hNUV
  have hU0:U⊆V0:=hUV.trans hV0
  have hUo:IsOpen U:=e.symm.isOpen_image_of_subset_source N.Uopen hNUt
  have hVo':IsOpen V:=e.symm.isOpen_image_of_subset_source N.Vopen hNVt
  have hJmapsV:MapsTo J V N.V:=by
    rintro z ⟨w,hw,rfl⟩
    rw [←heJ (e.symm w),e.right_inv (hNVt hw)]
    exact hw
  have hJmapsU:MapsTo J U N.U:=by
    rintro z ⟨w,hw,rfl⟩
    rw [←heJ (e.symm w),e.right_inv (hNUt hw)]
    exact hw
  have hImgU:J '' U=N.U:=by
    exact subset_antisymm hJmapsU.image_subset (fun w hw=>⟨e.symm w,⟨w,hw,rfl⟩,by rw [←heJ,e.right_inv (hNUt hw)]⟩)
  have hImgV:J '' V=N.V:=by
    exact subset_antisymm hJmapsV.image_subset (fun w hw=>⟨e.symm w,⟨w,hw,rfl⟩,by rw [←heJ,e.right_inv (hNVt hw)]⟩)
  have hJbackV(z:ℂ)(hz:z∈V0)(hJ:J z∈N.V):z∈V:=by
    have hzS:z∈e.source:=heS.symm ▸ hOldV hz
    exact ⟨J z,hJ,by rw [←heJ z,e.left_inv hzS]⟩
  have hJbackU(z:ℂ)(hz:z∈V0)(hJ:J z∈N.U):z∈U:=by
    have hzS:z∈e.source:=heS.symm ▸ hOldV hz
    exact ⟨J z,hJ,by rw [←heJ z,e.left_inv hzS]⟩
  have h0V0:(0:ℂ)∈V0:=hOld0
  have h0U:(0:ℂ)∈U:=hJbackU 0 h0V0 (hJ0.symm ▸ littleFill_subset_U N hN0)
  -- All model orbit points in the cap have exact physical preimages in V0.
  have hStep(z:ℂ)(hz:z∈V0)(hz':g (J z)∈J '' V0):F z∈V0:=by
    obtain ⟨w,hw,he⟩:=hz'
    have hFL:F z∈L.V:=L.maps (hV0U hz)
    have hEq:J (F z)=J w:=(hConj z hz).trans he.symm
    exact (hJi hFL (hOldV hw) hEq).symm ▸ hw
  have hOrbit(z:ℂ)(hz:z∈V)(j:ℕ)(hj:j≤m):F^[j] z∈V0∧J (F^[j] z)=g^[j] (J z):=by
    induction j with
    | zero=>exact ⟨hV0 hz,rfl⟩
    | succ j ih=>
      obtain ⟨hOld,hEq⟩:=ih (Nat.le_of_succ_le hj)
      have hNext:g (J (F^[j] z))∈J '' V0:=by
        rw [hEq,←iterate_succ_apply' g j (J z)]
        exact hModelCap (j+1) hj ⟨J z,hJmapsV hz,rfl⟩
      refine ⟨?_,?_⟩
      · rw [iterate_succ_apply'];exact hStep _ hOld hNext
      · rw [iterate_succ_apply',iterate_succ_apply',hConj _ hOld,hEq]
  have hGF:G=f^[n*m]:=(iterate_mul f n m).symm
  have hMaps:MapsTo G U V:=by
    intro z hz
    obtain ⟨hz0,he⟩:=hOrbit z (hUV hz) m le_rfl
    exact hJbackV _ hz0 (he.symm ▸ N.maps (hJmapsU hz))
  have hCUc:IsCompact (e.symm '' closure N.U):=
    N.compactClosure.image_of_continuousOn (e.continuousOn_symm.mono (N.closureIn.trans hNVt))
  have hClU:closure U⊆e.symm '' closure N.U:=closure_minimal (image_mono subset_closure) hCUc.isClosed
  have hClV:closure U⊆V:=hClU.trans (image_mono N.closureIn)
  have hCompact:IsCompact (closure U):=hCUc.of_isClosed_subset isClosed_closure hClU
  have hFront:∀z∈frontier U,G z∉V:=by
    intro z hz hGV
    have hzV:=hClV (frontier_subset_closure hz)
    obtain ⟨w,hw,he⟩:=hClU (frontier_subset_closure hz)
    have hJw:J z=w:=by
      rw [←he,←heJ,e.right_inv (hNVt (N.closureIn hw))]
    have hJFr:J z∈frontier N.U:=by
      rw [N.Uopen.frontier_eq,hJw]
      refine ⟨hw,?_⟩
      intro hWU
      exact ((hUo.frontier_eq ▸ hz).2) ⟨w,hWU,he⟩
    have hJGF: J (G z)=g^[m] (J z):=(hOrbit z hzV m le_rfl).2
    exact N.frontierAvoid _ hJFr (hJGF ▸ hJmapsV hGV)
  have hSkipNew:∀z∈U,∀i:ℕ,0 < i → i < n*m → f^[i] z≠0:=by
    intro z hz i hi hin hZ
    let j:=i/n
    let r:=i%n
    have hr:r<n:=Nat.mod_lt _ hn
    have hj:j<m:=(Nat.div_lt_iff_lt_mul hn).2 (by simpa [mul_comm] using hin)
    have hI:i=r+n*j:=(Nat.mod_add_div i n).symm
    have hStepEq:f^[i] z=f^[r] (F^[j] z):=by
      rw [←iterate_mul,←iterate_add_apply,←hI]
    have hzF: F^[j] z∈V0∧J (F^[j] z)=g^[j] (J z):=hOrbit z (hUV hz) j hj.le
    have hNewZ:f^[r] (F^[j] z)=0:=hStepEq.symm ▸ hZ
    by_cases hr0:r=0
    · rw [hr0,iterate_zero,id_eq] at hNewZ
      have hj0:0<j:=by
        apply Nat.pos_of_ne_zero
        intro he
        have hZero:i=0:=by
          calc
            i = r+n*j := hI
            _ = 0 := by rw [hr0,he,mul_zero,add_zero]
        exact hi.ne' hZero
      have hGZ:g^[j] (J z)=0:=by rw [←hzF.2,hNewZ,hJ0]
      exact hNSkip _ (hJmapsU hz) j hj0 hj hGZ
    · exact hSkipOld _ (hV0U hzF.1) r (Nat.pos_of_ne_zero hr0) hr hNewZ
  have hNoncrit:∀z∈U,z≠0→deriv G z≠0:=by
    intro z hz hne
    rw [hGF,deriv_iterate_eq_cycleMultiplier]
    intro he
    obtain ⟨i,hi,hZ⟩:=(cycleMultiplier_eq_zero_iff hd _ _ _).1 he
    rcases Nat.eq_zero_or_pos i with rfl|hi0
    · exact hne (by simpa using hZ)
    · exact hSkipNew z hz i hi0 hi hZ
  let Lnew:LittleReturn d c (n*m):=⟨U,V,hUo,hVo',hCompact,hClV,by simpa [hGF] using hMaps,
    by simpa [hGF] using hFront,by simpa [hGF] using hNoncrit⟩
  have hNuc:IsPreconnected N.U:=hNU.symm ▸ isPreconnected_connectedComponentIn
  have hUc:IsPreconnected U:=hNuc.image _ (e.continuousOn_symm.mono hNUt)
  have hUeq:U=connectedComponentIn (G ⁻¹' V) 0:=by
    let W:=connectedComponentIn (G ⁻¹' V) 0
    have hW:W⊆G ⁻¹' V:=connectedComponentIn_subset _ _
    refine subset_antisymm (hUc.subset_connectedComponentIn h0U hMaps) ?_
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUo
      ⟨0,mem_connectedComponentIn (hMaps h0U),h0U⟩ ?_
    rintro z ⟨hz,hWz⟩
    by_contra h
    exact hFront z (by rw [hUo.frontier_eq];exact ⟨hz,h⟩) (hW hWz)
  have hVb:Bornology.IsBounded V:=L.compactClosure.isBounded.subset (hV0.trans (hV0U.trans subset_closure))
  have hVc:IsPreconnected V:=hNConn.image _ (e.continuousOn_symm.mono hNVt)
  have hVSC:IsSimplyConnected V:=by
    have hs:IsSimplyConnected N.V:=TauCeti.isSimplyConnected_of_filledHull_subset N.Vopen
      ⟨⟨0,hNUV (littleFill_subset_U N hN0)⟩,hNConn⟩
      (TauCeti.filledHull_eq_self hNFull (unbounded_compl_of_bounded hNB)).le
    let H:=e.symm.homeomorphOfImageSubsetSource hNVt (rfl:e.symm '' N.V=V)
    letI:SimplyConnectedSpace N.V:=hs.simplyConnectedSpace
    exact H.symm.toHomotopyEquiv.simplyConnectedSpace
  have hVFull:IsPreconnected Vᶜ:=compl_preconnected_of_all_components_unbounded hVb
    (fun w hw hb=>hw (hVSC.filledHull_subset hVo' (TauCeti.mem_filledHull_iff.2 hb)))
  have hGConj(z:ℂ)(hz:z∈U):J (G z)=g^[m] (J z):=(hOrbit z (hUV hz) m le_rfl).2
  have hNewK(z:ℂ)(hz:z∈V0):z∈littleFill Lnew↔J z∈littleFill N:=by
    constructor
    · intro hzK j
      have hIter(i:ℕ):(G^[i]) z∈U:=by
        rw [hGF]
        exact hzK i
      have hConjI(i:ℕ):J (G^[i] z)=(((g^[m])^[i]) (J z)):=by
        induction i with
        | zero=>rfl
        | succ i ih=>rw [iterate_succ_apply',iterate_succ_apply',hGConj _ (hIter i),ih]
      change (g^[m])^[j] (J z)∈N.U
      rw [←hConjI j]
      exact hJmapsU (hIter j)
    · intro hzK
      have hInv:MapsTo (g^[m]) (littleFill N) (littleFill N):=fun w hw=>littleFill_return_invariant N hw
      have hIter(i:ℕ):G^[i] z∈U∧J (G^[i] z)=(g^[m])^[i] (J z):=by
        induction i with
        | zero=>exact ⟨hJbackU z hz (littleFill_subset_U N hzK),rfl⟩
        | succ i ih=>
          obtain ⟨hIU,hJI⟩:=ih
          have hNextV:G (G^[i] z)∈V0:=(hOrbit _ (hUV hIU) m le_rfl).1
          have he:J (G (G^[i] z))=(g^[m])^[i+1] (J z):=by rw [hGConj _ hIU,hJI,iterate_succ_apply']
          have hmK: (g^[m])^[i+1] (J z)∈littleFill N:=hInv.iterate _ hzK
          rw [iterate_succ_apply']
          exact ⟨hJbackU _ hNextV (he.symm ▸ littleFill_subset_U N hmK),by simpa only [iterate_succ_apply'] using he⟩
      intro i
      change (f^[n*m])^[i] z∈U
      rw [←hGF]
      exact (hIter i).1
  have hNew0:(0:ℂ)∈littleFill Lnew:=(hNewK 0 h0V0).2 (hJ0.symm ▸ hN0)
  have hNewImg:J '' littleFill Lnew=littleFill N:=by
    ext w;constructor
    · rintro ⟨z,hz,rfl⟩;exact (hNewK z (hU0 (littleFill_subset_U Lnew hz))).1 hz
    · intro hw
      let z:=e.symm w
      have hwU:=littleFill_subset_U N hw
      have hzU:z∈U:=⟨w,hwU,rfl⟩
      have hzV:=hU0 hzU
      have hJz:J z=w:=by rw [←heJ,e.right_inv (hNUt hwU)]
      exact ⟨z,(hNewK z hzV).2 (hJz.symm ▸ hw),hJz⟩
  have hNestK:littleFill Lnew⊆littleFill L:=by
    intro z hz i
    let j:=i/m
    let r:=i%m
    have hr:r<m:=Nat.mod_lt _ hm
    have hi:i=r+m*j:=(Nat.mod_add_div i m).symm
    have hjU:G^[j] z∈U:=by
      rw [hGF]
      exact hz j
    change F^[i] z∈L.U
    rw [hi,iterate_add_apply,iterate_mul]
    exact hV0U ((hOrbit _ (hUV hjU) r hr.le).1)
  exact ⟨Lnew,hU0,hV0,hImgU,hImgV,by change U=connectedComponentIn ((f^[n*m]) ⁻¹' V) 0;rw [←hGF];exact hUeq,
    hVc,hVb,hVFull,hSkipNew,hNew0,hNestK,hNewImg⟩

end GeneralMultibrot.ActualHybridLiftLittleReturn
