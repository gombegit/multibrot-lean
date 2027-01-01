/- Actual closed components of corrected-map inverse marked Jordan
domains. Regular local homeomorphism and true Jordan connected approach
are enough; no holomorphicity of the corrected iterate is required. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoMarkedCover
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Approach
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
namespace GeneralMultibrot.ActualPrimitivePseudoClosedComponents
set_option autoImplicit false
set_option maxHeartbeats 3800000

theorem same_component_of_approach {U N:Set ℂ}{x a b:ℂ}
    (ha:a∈U)(hb:b∈U)(hN:N∈𝓝 x)(hC:IsPreconnected (U∩N))
    (hx:x∈closure (connectedComponentIn U a))
    (hx':x∈closure (connectedComponentIn U b)):
    connectedComponentIn U a=connectedComponentIn U b:=by
  obtain ⟨u,huN,hu⟩:=mem_closure_iff_nhds.1 hx N hN
  obtain ⟨v,hvN,hv⟩:=mem_closure_iff_nhds.1 hx' N hN
  have huU:=connectedComponentIn_subset U a hu
  have hvU:=connectedComponentIn_subset U b hv
  have hSub:=hC.subset_connectedComponentIn (show u∈U∩N from ⟨huU,huN⟩) inter_subset_left
  have hvu:v∈connectedComponentIn U u:=hSub ⟨hvU,hvN⟩
  rw[connectedComponentIn_eq hu,connectedComponentIn_eq hv]
  exact connectedComponentIn_eq hvu

theorem actual_jordan_preimage_approach {F:ℂ→ℂ}(hF:Continuous F){B:Set ℂ}
    (hJ:TauCeti.IsJordanDomain B){z:ℂ}(hcl:z∈closure (F⁻¹'B))
    (hReg:IsLocalHomeomorphOn F (F⁻¹'frontier B)):
    ∃N∈𝓝 z,IsPreconnected (F⁻¹'B∩N):=by
  by_cases hz:F z∈B
  · obtain ⟨r,hr,hrSub⟩:=Metric.mem_nhds_iff.1 ((hJ.isOpen.preimage hF).mem_nhds hz)
    exact ⟨ball z r,ball_mem_nhds _ hr,by rw[inter_eq_right.mpr hrSub];exact (convex_ball z r).isPreconnected⟩
  have hIm:F z∈closure B:=((mapsTo_preimage F B).closure hF) hcl
  have hfr:F z∈frontier B:=by rw[frontier,hJ.isOpen.interior_eq];exact ⟨hIm,hz⟩
  obtain ⟨e,he,heq⟩:=hReg z hfr
  have hEF:(e:ℂ→ℂ)=F:=heq.symm
  have hzT:F z∈e.target:=hEF▸e.map_source he
  obtain ⟨N,hN,hSub,hC⟩:=TauCeti.isPreconnectedApproachAt_def.1
    (hJ.isPreconnectedApproachAt (a:=F z)) e.target (e.open_target.mem_nhds hzT)
  let V:=e.source∩F⁻¹'N
  have hV:V∈𝓝 z:=inter_mem (e.open_source.mem_nhds he) (hF.continuousAt.preimage_mem_nhds hN)
  have hEq:F⁻¹'B∩V=e.symm '' (B∩N):=by
    ext x;constructor
    · rintro ⟨hx,hs,hn⟩
      refine ⟨F x,⟨hx,hn⟩,?_⟩
      rw[←hEF];exact e.left_inv hs
    · rintro ⟨w,hw,rfl⟩
      have ht:=hSub hw.2
      have hEq:F (e.symm w)=w:=by rw[←hEF];exact e.right_inv ht
      exact ⟨by simpa only[mem_preimage,hEq] using hw.1,e.map_target ht,
        by simpa only[mem_preimage,hEq] using hw.2⟩
  refine ⟨V,hV,?_⟩
  rw[hEq]
  exact hC.image _ (e.continuousOn_symm.mono (inter_subset_right.trans hSub))

variable {d p n:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}
local notation "F"=>(criticalIter d c∘φ)
local notation "G"=>F^[n]

theorem actual_pseudo_level_frontier_regular
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (i:ZMod p)(z:ℂ)(hz:z∈frontier (M.B i)):
    z∉actualPseudoValues F n:=by
  rintro ⟨j,hj,rfl⟩
  have hIn:F^[j] 0∈M.B (j:ZMod p):=by
    simpa only[PseudoMarked.pre,mem_preimage,zero_add] using M.core_pre j 0 M.zero
  by_cases he:i=(j:ZMod p)
  · have hNot:F^[j] 0∉M.B i:=by
      rw[frontier,(M.Bopen i).interior_eq] at hz
      exact hz.2
    exact hNot (he.symm ▸ hIn)
  · exact disjoint_left.1 (hClosed he) (frontier_subset_closure hz) (subset_closure hIn)

theorem actual_pseudo_level_closed_disjoint (hd:2≤d)
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i))):
    Pairwise (Disjoint on fun Y:M.level n=>closure Y.val):=by
  intro A B hAB
  apply disjoint_left.2
  intro z hz hz'
  obtain ⟨i,a,ha,hA⟩:=A.property
  obtain ⟨j,b,hb,hB⟩:=B.property
  have hF:Continuous G:=(iterate_proper (c:=c) (φ:=φ) hd n).continuous
  have hAi:MapsTo G A.val (M.B i):=by rw[hA];exact connectedComponentIn_subset _ _
  have hBj:MapsTo G B.val (M.B j):=by rw[hB];exact connectedComponentIn_subset _ _
  have hzI:=(hAi.closure hF) hz
  have hzJ:=(hBj.closure hF) hz'
  have hij:i=j:=by by_contra hne;exact disjoint_left.1 (hClosed hne) hzI hzJ
  subst j
  have hPre:=closure_mono (show A.val⊆M.pre n i by rw[hA];exact connectedComponentIn_subset _ _) hz
  have hLoc:IsLocalHomeomorphOn G (G⁻¹'frontier (M.B i)):=
    (actual_pseudo_iterate_local (by omega:0<d) c φ M.φ0 n).mono (by
      intro x hx k hk he
      have hReg:=actual_pseudo_level_frontier_regular (n:=n) hClosed i (G x) hx
      apply hReg
      refine ⟨n-k,⟨by omega,by omega⟩,?_⟩
      change F^[n-k] 0=F^[n] x
      rw[←he,←iterate_add_apply,Nat.sub_add_cancel hk.le])
  obtain ⟨N,hN,hC⟩:=actual_jordan_preimage_approach hF (hJ i) hPre hLoc
  apply hAB
  apply Subtype.ext
  rw[hA,hB]
  exact same_component_of_approach ha hb hN hC (hA ▸ hz) (hB ▸ hz')
end GeneralMultibrot.ActualPrimitivePseudoClosedComponents
