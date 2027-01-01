/- Actual finite source Arch of the primitive retention model. Pairwise
disjoint target closures do not alone imply disjoint pullback
closures: the genuine iterate has no critical value on a marked
Jordan frontier, and local inverse transport of connected approach
regions proves the stronger physical statement. -/
module
public import GeneralMultibrot.ActualPrimitiveClosedMarkedTower
public import GeneralMultibrot.ActualGenericPuzzleJordan
public import GeneralMultibrot.RouteOrderA
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualBaseMonodromy
open GeneralMultibrot.PrimitiveActualMonodromyDiskModel
open GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualPrimitiveClosedSourceArch
set_option maxHeartbeats 4000000

/-- Connected approach regions at one point prohibit different open
components from having that point in both closures. -/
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
  rw [connectedComponentIn_eq hu,connectedComponentIn_eq hv]
  exact connectedComponentIn_eq hvu

/-- A genuine local inverse transports the Jordan target approach region
to a connected physical preimage approach region. -/
theorem actual_jordan_preimage_approach {d n:ℕ}(hd:2≤d){c:ℂ}{B:Set ℂ}
    (hJ:TauCeti.IsJordanDomain B){z:ℂ}
    (hcl:z∈closure ((criticalIter d c)^[n] ⁻¹' B))
    (hReg:∀w∈frontier B,w∉criticalValueSet d c n):
    ∃N∈𝓝 z,IsPreconnected (((criticalIter d c)^[n] ⁻¹' B)∩N):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  have hF:Continuous F:=(iterate_holo d c n).continuous
  by_cases hz:F z∈B
  · obtain ⟨r,hr,hrSub⟩:=Metric.mem_nhds_iff.1 ((hJ.isOpen.preimage hF).mem_nhds hz)
    exact ⟨ball z r,ball_mem_nhds _ hr,by rw [inter_eq_right.mpr hrSub];exact (convex_ball z r).isPreconnected⟩
  have hIm:F z∈closure B:=((mapsTo_preimage F B).closure hF) hcl
  have hfr:F z∈frontier B:=by
    rw [frontier, hJ.isOpen.interior_eq]
    exact ⟨hIm,hz⟩
  have hDer:=iterate_deriv_ne_zero hd c n (hReg (F z) hfr)
  have hs:=((iterate_holo d c n).analyticAt z).hasStrictDerivAt.hasStrictFDerivAt_equiv hDer
  let e:=hs.toOpenPartialHomeomorph F
  have hzE:z∈e.source:=hs.mem_toOpenPartialHomeomorph_source
  have hzT:F z∈e.target:=e.map_source hzE
  obtain ⟨N,hN,hSub,hC⟩:=TauCeti.isPreconnectedApproachAt_def.1
    (hJ.isPreconnectedApproachAt (a:=F z)) e.target (e.open_target.mem_nhds hzT)
  let V:=e.source∩F ⁻¹' N
  have hV:V∈𝓝 z:=inter_mem (e.open_source.mem_nhds hzE) (hF.continuousAt.preimage_mem_nhds hN)
  have he:F ⁻¹' B∩V=e.symm '' (B∩N):=by
    ext x
    constructor
    · rintro ⟨hx,hs,hn⟩
      exact ⟨F x,⟨hx,hn⟩,e.left_inv hs⟩
    · rintro ⟨w,hw,rfl⟩
      have ht:=hSub hw.2
      have heq:F (e.symm w)=w:=e.right_inv ht
      exact ⟨by simpa only [mem_preimage,heq] using hw.1,e.map_target ht,
        by simpa only [mem_preimage,heq] using hw.2⟩
  refine ⟨V,hV,?_⟩
  change IsPreconnected (F ⁻¹' B∩V)
  rw [he]
  exact hC.image _ (e.continuousOn_symm.mono (inter_subset_right.trans hSub))

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:Marked d p c}
local notation "N₀" => τ*p
local notation "F₀" => (criticalIter d c)^[N₀]

theorem actual_level_frontier_regular (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (i:ZMod p) (z:ℂ) (hz:z∈frontier (M.B i)):
    z∉criticalValueSet d c N₀:=by
  rintro ⟨j,hj,rfl⟩
  have hIn:criticalOrbit d c j∈M.B (j:ZMod p):=by
    change (criticalIter d c)^[j] 0∈M.B (j:ZMod p)
    have h:=M.core_pre j 0 M.zero
    simpa only [Marked.pre,mem_preimage,zero_add] using h
  by_cases he:i=(j:ZMod p)
  · have hNot:criticalOrbit d c j∉M.B i:=by
      rw [frontier,(M.Bopen i).interior_eq] at hz
      exact hz.2
    exact hNot (he.symm ▸ hIn)
  · exact disjoint_left.1 (hClosed he) (frontier_subset_closure hz) (subset_closure hIn)

/-- Distinct actual iterate-preimage components have disjoint physical
closures, even when both lie over the same target marked phase. -/
theorem actual_level_closed_disjoint (hd:2≤d)
    (hJ:∀ i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i))):
    Pairwise (Disjoint on fun Y:M.level N₀=>closure Y.val):=by
  intro A B hAB
  apply disjoint_left.2
  intro z hz hz'
  obtain ⟨i,a,ha,hA⟩:=A.property
  obtain ⟨j,b,hb,hB⟩:=B.property
  have hF:Continuous F₀:=(iterate_holo d c N₀).continuous
  have hAi:MapsTo F₀ A.val (M.B i):=by rw [hA];exact connectedComponentIn_subset _ _
  have hBj:MapsTo F₀ B.val (M.B j):=by rw [hB];exact connectedComponentIn_subset _ _
  have hzI:= (hAi.closure hF) hz
  have hzJ:= (hBj.closure hF) hz'
  have hij:i=j:=by by_contra hne;exact disjoint_left.1 (hClosed hne) hzI hzJ
  subst j
  have hPre:=closure_mono (show A.val⊆M.pre N₀ i by rw [hA];exact connectedComponentIn_subset _ _) hz
  obtain ⟨N,hN,hC⟩:=actual_jordan_preimage_approach hd (hJ i) hPre (actual_level_frontier_regular (τ:=τ) hClosed i)
  apply hAB
  apply Subtype.ext
  rw [hA,hB]
  exact same_component_of_approach ha hb hN hC (hA ▸ hz) (hB ▸ hz')

/-- Exact finite marked source labels, from true surjective marked
sheet-to-disk map; the number of phases is not used for a proxy. -/
theorem actual_level_finite (O:Outer M)(hd:2≤d):Finite (M.level N₀):=by
  letI:=sheet_finite (τ:=τ) O hd
  exact Finite.of_surjective (fun x:ZMod p × Sheet (τ:=τ) O=>dk O hd x.1 x.2)
    (fun Y=>by obtain ⟨a,ha⟩:=dk_surj O hd Y;exact ⟨(ov Y,a),ha⟩)

open GeneralMultibrot.ActualGenericPuzzleJordan
/-- The actual pinned RouteOrder Arch: all finite closed preimage
islands, plus the closed outer complementary island. Every island is
the closure of its own literal interior. -/
def actual_source_arch (O:Outer M)(hd:2≤d)(hc:c∈multibrotSet d)
    (hO:O.U={z:ℂ|greenPotential d c z<1})
    (hJ:∀ i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (hSub:∀i,closure (M.B i)⊆O.U):Arch ℂ (Option (M.level N₀)):=by
  let V:=F₀ ⁻¹' O.U
  have hVo:IsOpen V:=O.Uopen.preimage (iterate_holo d c N₀).continuous
  have hvEq:V={z:ℂ|greenPotential d c z<1/(d:ℝ)^N₀}:=by
    ext z
    change F₀ z∈O.U ↔ greenPotential d c z<1/(d:ℝ)^N₀
    rw [hO,mem_setOf_eq,greenPotential_iterate d hd]
    simpa only [mul_comm] using (lt_div_iff₀ (by positivity : 0<(d:ℝ)^N₀)).symm
  have hVJ:=actual_green_cap_jordan hd hc (show 0<1/(d:ℝ)^N₀ by positivity)
  have hVr:interior (closure V)=V:=by
    rw [hvEq]
    have hC:=hVJ.isJordanCurve_frontier
    have hEq:=hC.eq_filledHull_sdiff_of_isOpen_of_isBounded hVJ.isOpen hVJ.isBounded
    conv_lhs => rw [hEq,hC.closure_filledHull_sdiff,hC.interior_filledHull]
    exact hEq.symm
  have hBound(Y:M.level N₀):closure Y.val⊆V:=by
    obtain ⟨i,x,hx,hY⟩:=Y.property
    have hMap:MapsTo F₀ Y.val (M.B i):=by rw [hY];exact connectedComponentIn_subset _ _
    exact fun z hz=>hSub i ((hMap.closure (iterate_holo d c N₀).continuous) hz)
  let I:Option (M.level N₀)→Set ℂ:=fun a=>match a with|none=>Vᶜ|some Y=>closure Y.val
  let U:Option (M.level N₀)→Set ℂ:=fun a=>match a with|none=>(closure V)ᶜ|some Y=>Y.val
  haveI:=actual_level_finite (τ:=τ) O hd
  refine ⟨I,U,univ,inferInstance,?_,?_,?_,?_,?_⟩
  · rintro (_|Y)
    · exact hVo.isClosed_compl
    · exact isClosed_closure
  · rintro (_|Y)
    · exact isClosed_closure.isOpen_compl
    · obtain ⟨i,x,hx,hY⟩:=Y.property
      change IsOpen Y.val
      rw [hY]
      exact (M.pre_open hd N₀ i).connectedComponentIn
  · rintro (_|A) (_|B) z hz hz'
    · rfl
    · exact False.elim (hz (hBound B hz'))
    · exact False.elim (hz' (hBound A hz))
    · congr 1
      by_contra hne
      exact disjoint_left.1 (actual_level_closed_disjoint (τ:=τ) hd hJ hClosed hne) hz hz'
  · rintro (_|Y)
    · exact compl_subset_compl.mpr subset_closure
    · exact subset_closure
  · rintro (_|Y)
    · change Vᶜ⊆closure ((closure V)ᶜ)
      rw [closure_compl,hVr]
    · exact subset_rfl

end GeneralMultibrot.ActualPrimitiveClosedSourceArch
