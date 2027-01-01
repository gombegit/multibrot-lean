/- Reconstructed actual complete d-rank census. All marks are
vertices of the actual strip, and each open angular band is proved
inside its SAME connected raw component. Fresh check required. -/
module
public import GeneralMultibrot.ActualB13RawBoundaryChannel
public import GeneralMultibrot.ActualPhaseAValueAccessAngles
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRawBoundaryPairs
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualMarkedRaySheet GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCoLandingPeriod (phaseAngle_eq_iff)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4300000

structure RawRankCensus {d:ℕ}(hd:2≤d)(c:ℂ)(n:ℕ)(a:ℂ)(A B H:ℝ)(Q W:Set ℂ) where
  Uall:Fin d→ℝ
  Vall:Fin d→ℝ
  k:Fin d→ℤ
  v:Fin d→ℂ
  w:Fin d→ℂ
  sorted:StrictMono Uall
  left:∀j,(d:ℝ)^n*Uall j=A+k j
  right:∀j,(d:ℝ)^n*Vall j=B+k j
  bounds:∀j,A≤Uall j∧Uall j < Vall j∧Vall j≤B
  separation:∀i j,i < j→Vall i < Uall j
  first:Uall ⟨0,by omega⟩=A
  last:Vall ⟨d-1,by omega⟩=B
  v0:v ⟨0,by omega⟩=a
  wlast:w ⟨d-1,by omega⟩=a
  vInj:Injective v
  wInj:Injective w
  vFiber:range v={z|z∈Q∧(criticalIter d c)^[n] z=a}
  wFiber:range w={z|z∈Q∧(criticalIter d c)^[n] z=a}
  vLand:∀j,Uall j∈landingAngles d hd c (v j)
  wLand:∀j,Vall j∈landingAngles d hd c (w j)
  band:∀j,physicalStrip hd c '' (Ioo 0 (H/(d:ℝ)^n)×ˢ Ioo (Uall j) (Vall j))⊆W

theorem actual_rank_angle_phase_inj {A B u v:ℝ}(hBA:B < A+1)
    (hu:u∈Icc A B)(hv:v∈Icc A B)(h:phaseAngle u=phaseAngle v):u=v:=by
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 h
  have hL:(-1:ℝ) < j:=by linarith[hu.1,hu.2,hv.1,hv.2]
  have hR:(j:ℝ) < 1:=by linarith[hu.1,hu.2,hv.1,hv.2]
  have hL':(-1:ℤ) < j:=by exact_mod_cast hL
  have hR':j < 1:=by exact_mod_cast hR
  have h0:j=0:=by omega
  simpa[h0] using hj

theorem actual_complete_raw_rank_census {d n:ℕ}(hd:2≤d)
    {c a b:ℂ}(hc:c∈multibrotSet d){A B H:ℝ}{Q W:Set ℂ}
    (hH:0 < H)(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hReg:a∉criticalValueSet d c n)(ha:a∈Q)(haF:(criticalIter d c)^[n] a=a)
    (M:MarkedStrip hd c n a A B H Q W)
    (hW:W=connectedComponentIn (((criticalIter d c)^[n])⁻¹' sectorBelow hd c A B H a) b)
    (hNormalize:∀v∈Q,v≠a→∀θ∈landingAngles d hd c v,∃α:ℝ,
      α∈Ioo A B∧α∈landingAngles d hd c v∧phaseAngle α=phaseAngle θ):
    Nonempty (RawRankCensus hd c n a A B H Q W):=by
  classical
  let f:=criticalIter d c
  let D:ℝ:=(d:ℝ)^n
  have hD:0 < D:=by dsimp[D];positivity
  have hDQ:((d^n:ℕ):ℝ)=D:=by dsimp[D];norm_cast
  have hAt:∀j:Fin d,M.x j∈Q∧f^[n] (M.x j)=a:=by
    intro j
    have hmem : M.x j ∈ range M.x := mem_range_self j
    rw [M.filled_fiber] at hmem
    exact hmem
  have hAL:∀j:Fin d,∃u:ℝ,u∈Ico A B∧u∈landingAngles d hd c (M.x j)∧
      (phaseAngle u)^(d^n)=phaseAngle A:=by
    intro j
    by_cases h:M.x j=a
    · exact ⟨A,⟨le_rfl,hAB⟩,h.symm ▸ hA,hAP⟩
    · have hQ:∃θ:ℝ,θ∈landingAngles d hd c (M.x j)∧(phaseAngle θ)^(d^n)=phaseAngle A:=by
        rcases M.pair_power j with hP|hP
        · exact ⟨M.L j,(M.pair_gap j).1.1,hP.1⟩
        · exact ⟨M.R j,(M.pair_gap j).1.2.1,hP.2⟩
      obtain ⟨θ,hθ,hθP⟩:=hQ
      obtain ⟨u,hu,hUL,hUP⟩:=hNormalize _ (hAt j).1 h θ hθ
      exact ⟨u,⟨hu.1.le,hu.2⟩,hUL,by rw[hUP];exact hθP⟩
  choose U hUI hUL hUP using hAL
  have hUJ:∀j:Fin d,∃k:ℤ,D*U j=A+k:=by
    intro j
    have h:phaseAngle (D*U j)=phaseAngle A:=by
      rw[←hDQ,phaseAngle_pow];exact hUP j
    exact phaseAngle_eq_iff.1 h
  choose K hK using hUJ
  have hUi:Injective U:=by
    intro j l h
    apply M.injective_x
    exact tendsto_nhds_unique (hUL j) (h.symm ▸ hUL l)
  let C:=Finset.univ.image U
  have hCard:C.card=d:=by dsimp[C];rw[Finset.card_image_of_injective _ hUi,Finset.card_univ,Fintype.card_fin]
  let E:=C.orderEmbOfFin hCard
  have hE:∀i:Fin d,∃j:Fin d,U j=E i:=by
    intro i
    obtain ⟨j,_,hJ⟩:=Finset.mem_image.1 (C.orderEmbOfFin_mem hCard i)
    exact ⟨j,hJ⟩
  choose J hJ using hE
  have hJi:Injective J:=fun i j h=>E.injective ((hJ i).symm.trans ((congrArg U h).trans (hJ j)))
  have hJs:Surjective J:=(Finite.injective_iff_surjective.1 hJi)
  let v:=M.x∘J
  let Ua:Fin d→ℝ:=E
  let k:=K∘J
  let Va:=fun j:Fin d=>Ua j+(B-A)/D
  have hEq:∀j,Ua j=U (J j):=fun j=>(hJ j).symm
  have hLeft:∀j,D*Ua j=A+k j:=fun j=>by rw[hEq];exact hK _
  have hRight:∀j,D*Va j=B+k j:=by
    intro j
    change D*(Ua j+(B-A)/D)=B+k j
    rw[mul_add,hLeft]
    field_simp <;> ring
  have hA0:∀j,A≤Ua j∧Ua j < B:=fun j=>by rw[hEq];exact hUI (J j)
  have hUV:∀j,Ua j < Va j:=fun j=>lt_add_of_pos_right _ (div_pos (sub_pos.2 hAB) hD)
  have hBfix:phaseAngle (D*B)=phaseAngle B:=by rw[←hDQ,phaseAngle_pow];exact hBP
  obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 hBfix
  have hVB:∀j,Va j≤B:=by
    intro j
    have h:=mul_lt_mul_of_pos_left (hA0 j).2 hD
    rw[hLeft,hm] at h
    have hkm:(k j:ℝ) < (m:ℝ)+1:=by linarith
    have hkm':k j < m+1:=by exact_mod_cast hkm
    apply le_of_mul_le_mul_left _ hD
    rw[hRight,hm]
    exact add_le_add le_rfl (by exact_mod_cast (show k j≤m by omega))
  have hSep:∀i j,i < j→Va i < Ua j:=by
    intro i j hij
    have H:=mul_lt_mul_of_pos_left (E.strictMono hij) hD
    change D*Ua i < D*Ua j at H
    rw[hLeft,hLeft] at H
    have hKij:(k i:ℝ) < k j:=by linarith
    have hKij':k i < k j:=by exact_mod_cast hKij
    have hKij2:(k i:ℝ)+1≤k j:=by exact_mod_cast (show k i+1≤k j by omega)
    apply lt_of_mul_lt_mul_left _ hD.le
    rw[hRight,hLeft]
    linarith
  have hvF:range v={z|z∈Q∧f^[n] z=a}:=by
    rw[show range v=range M.x from by dsimp[v];rw[range_comp,hJs.range_eq,image_univ]]
    exact M.filled_fiber
  have hVland:∀j,Ua j∈landingAngles d hd c (v j):=fun j=>by rw[hEq];exact hUL _
  have hBand:∀j,physicalStrip hd c '' (Ioo 0 (H/D)×ˢ Ioo (Ua j) (Va j))⊆W:=by
    intro j
    exact actual_regular_boundary_raw_channel hd hc hH hAB hB1 hA hB hReg hW
      (M.filled_capture ((hAt (J j)).1)) (hVland j) (hLeft j) (hRight j)
  obtain ⟨eB,heB⟩:=exact_iterate_landing_preimages hd (globalChart d hd) hc (norm_phaseAngle B) n hReg hB
  have hVP:∀j,(phaseAngle (Va j))^(d^n)=phaseAngle B:=by
    intro j
    rw[←phaseAngle_pow,hDQ,hRight,phaseAngle_add_int]
  let w:=fun j:Fin d=>(eB ⟨phaseAngle (Va j),hVP j⟩:ℂ)
  have hWL:∀j,Va j∈landingAngles d hd c (w j):=fun j=>heB _
  have hWfix:∀j,f^[n] (w j)=a:=fun j=>(eB ⟨phaseAngle (Va j),hVP j⟩).2
  have hWC:∀j,w j∈closure W:=by
    intro j
    have hLand:Tendsto (fun s=>physicalStrip hd c (s,Va j)) (𝓝[>]0) (𝓝 (w j)):=by
      simp only[physicalStrip_eq_angle_ray];exact hWL j
    have H:∀t∈Ioo 0 (H/D),physicalStrip hd c (t,Va j)∈closure W:=by
      intro t ht
      have hφ:Continuous (fun u:ℝ=>physicalStrip hd c (t,u)):=
        (continuousOn_physicalStrip hd hc).comp_continuous (continuous_const.prodMk continuous_id) (fun _=>ht.1)
      have hV:Va j∈closure (Ioo (Ua j) (Va j)):=by rw[closure_Ioo (hUV j).ne];exact ⟨(hUV j).le,le_rfl⟩
      exact closure_mono (show (fun u:ℝ=>physicalStrip hd c (t,u)) '' Ioo (Ua j) (Va j)⊆W from by
        rintro _ ⟨u,hu,rfl⟩;exact hBand j ⟨(t,u),⟨ht,hu⟩,rfl⟩) (mem_closure_image hφ.continuousAt hV)
    exact isClosed_closure.mem_of_tendsto hLand
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (div_pos hH hD)) H)
  have hwQ:∀j,w j∈range M.x:=fun j=>M.boundary_fiber.symm ▸ ⟨hWC j,hWfix j⟩
  have hwI:Injective w:=by
    intro i j h
    have hh:eB ⟨phaseAngle (Va i),hVP i⟩=eB ⟨phaseAngle (Va j),hVP j⟩:=Subtype.ext h
    have he:phaseAngle (Va i)=phaseAngle (Va j):=congrArg Subtype.val (eB.injective hh)
    have he':Va i=Va j:=actual_rank_angle_phase_inj hB1 ⟨(hA0 i).1.trans (hUV i).le,hVB i⟩
      ⟨(hA0 j).1.trans (hUV j).le,hVB j⟩ he
    apply E.injective
    change Ua i=Ua j
    dsimp[Va] at he'
    linarith
  have hwR:range w=range M.x:=by
    have hF:∀j,∃i:Fin d,M.x i=w j:=fun j=>hwQ j
    choose g hg using hF
    have hgi:Injective g:=fun i j h=>hwI ((hg i).symm.trans ((congrArg M.x h).trans (hg j)))
    have hgs:Surjective g:=Finite.injective_iff_surjective.1 hgi
    ext z
    constructor
    · rintro ⟨j,rfl⟩;exact hwQ j
    · rintro ⟨i,rfl⟩;obtain ⟨j,hj⟩:=hgs i
      exact ⟨j,by rw[←hg j,hj]⟩
  have hwF:range w={z|z∈Q∧f^[n] z=a}:=hwR.trans M.filled_fiber
  obtain ⟨i,hi⟩:a∈range v:=hvF.symm ▸ ⟨ha,haF⟩
  have hI:Ua i=A:=by
    have h1:(phaseAngle (Ua i))^(d^n)=phaseAngle A:=by rw[hEq];exact hUP (J i)
    have hP:phaseAngle (Ua i)=phaseAngle A:=by
      by_contra he
      exact distinct_iterate_lifted_landings hd (globalChart d hd) hc (norm_phaseAngle _) (norm_phaseAngle A) n
        (h1.trans hAP.symm) he hReg ((show v i∈{z|z∈Q∧f^[n] z=a} from hvF ▸ mem_range_self i).2)
        haF (hVland i) hA hi
    exact actual_rank_angle_phase_inj hB1 ⟨(hA0 i).1,((hA0 i).2).le⟩ ⟨le_rfl,hAB.le⟩ hP
  have hi0:(⟨0,by omega⟩:Fin d) ≤ i := Nat.zero_le _
  have hUa0:Ua ⟨0,by omega⟩=A:=le_antisymm ((E.monotone hi0).trans_eq hI) (hA0 _).1
  have hv0:v ⟨0,by omega⟩=a:=by
    have hh := hVland ⟨0,by omega⟩
    rw [hUa0] at hh
    exact tendsto_nhds_unique hh hA
  obtain ⟨j,hj⟩:a∈range w:=hwF.symm ▸ ⟨ha,haF⟩
  have hLast:Va j=B:=by
    have h1:(phaseAngle (Va j))^(d^n)=phaseAngle B:=hVP j
    have hP:phaseAngle (Va j)=phaseAngle B:=by
      by_contra he
      exact distinct_iterate_lifted_landings hd (globalChart d hd) hc (norm_phaseAngle _) (norm_phaseAngle B) n
        (h1.trans hBP.symm) he hReg (hWfix j) haF (hWL j) hB hj
    exact actual_rank_angle_phase_inj hB1 ⟨(hA0 j).1.trans (hUV j).le,hVB j⟩ ⟨hAB.le,le_rfl⟩ hP
  let last:Fin d:=⟨d-1,by omega⟩
  have hjl:j≤last:=by change j.val≤d-1;omega
  have hVL:Va last=B:=by
    have H:Ua j≤Ua last:=E.monotone hjl
    have H':Va j≤Va last:=add_le_add H le_rfl
    rw[hLast] at H'
    exact le_antisymm (hVB _) H'
  have hwL:w last=a:=by
    have hh := hWL last
    rw [hVL] at hh
    exact tendsto_nhds_unique hh hB
  exact ⟨⟨Ua,Va,k,v,w,E.strictMono,hLeft,hRight,fun j=>⟨(hA0 j).1,hUV j,hVB j⟩,
    hSep,hUa0,hVL,hv0,hwL,M.injective_x.comp hJi,hwI,hvF,hwF,hVland,hWL,hBand⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
