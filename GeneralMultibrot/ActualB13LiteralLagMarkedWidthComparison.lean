/-  Exact all-mark comparison on the actual filled lag domain, not
on any normalized hybrid substitute. The source reservoir and actual
local selected end system are related through the literal old
filled-end projection; the only geometric matching here is that the
retained finite family exhausts K_i ∩ laterUnion. -/
module
public import GeneralMultibrot.ActualDLLocalWidthComparison
public import GeneralMultibrot.ActualALPhysicalMarkedEndSystem
public import GeneralMultibrot.ActualRingOuterReversal
public import GeneralMultibrot.ActualPrimitiveOuterWidth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualDLLocalWidthComparison
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualPrimitiveOuterWidth
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_literal_lag_marked_width_comparison {p r m:ℕ}{V:Set ℂ}
    {K:Fin p→Set ℂ}{L:Fin r→Set ℂ}(i:Fin p)(j:Fin m→Fin r)
    (hVo:IsOpen V)(hVs:IsSimplyConnected V)(hVb:IsBounded V)
    (hK:∀k,IsCompact (K k))(hKc:∀k,IsPreconnected (K k))
    (hKf:∀k,IsPreconnected (K k)ᶜ)(hKn:∀k,(K k).Nontrivial)
    (hKV:∀k,K k⊆V)(hKDis:Pairwise (fun k l=>Disjoint (K k) (K l)))
    (hL:∀k,IsCompact (L k))(hLc:∀k,IsPreconnected (L k))
    (hLf:∀k,IsPreconnected (L k)ᶜ)(hLn:∀k,(L k).Nontrivial)
    (hLK:(⋃k,L k)⊆⋃k,K k)(hMeet:∀k,(K k∩⋃l,L l).Nonempty)
    (hExact:⋃k:Fin m,L (j k)=K i∩⋃l,L l)
    (A:FilledEnd (physicalDomain V K) (K i))
    (G:MarkedSystem V L)(M:MarkedSystem A.D (fun k:Fin m=>A.H '' L (j k))):
    ((∀k:Fin m,(G.h (some (j k)))⁻¹≤(M.h (some k))⁻¹)∧
        (∀k:Fin m,(M.h (some k))⁻¹≤(G.h (some (j k)))⁻¹+A.h⁻¹))∧
      (M.h none)⁻¹≤A.h⁻¹:=by
  have hSub(k:Fin m):L (j k)⊆K i∩⋃l,L l:=by
    rw[←hExact]
    exact subset_iUnion (fun k:Fin m=>L (j k)) k
  have hDom:physicalDomain A.D (fun k:Fin m=>A.H '' L (j k))=A.D\A.H '' (K i∩⋃l,L l):=by
    unfold physicalDomain
    rw[←hExact,image_iUnion]
  have hEach(k:Fin m):((G.h (some (j k)))⁻¹≤(M.h (some k))⁻¹)∧
      (M.h (some k))⁻¹≤(G.h (some (j k)))⁻¹+A.h⁻¹:=by
    have U:UniversalEnd (A.D\A.H ''(K i∩⋃l,L l)) (𝓝ˢ (A.H '' L (j k)))
        (M.θ k) (M.P (some k)) (M.h (some k)):=by rw[←hDom];exact M.Uend k
    have W:UniversalEnd (V\⋃l,L l) (𝓝ˢ (L (j k))) (G.θ (j k))
        (G.P (some (j k))) (G.h (some (j k))):=G.Uend (j k)
    have h:=actual_DL_local_width_comparison i hVo hVs hVb (isCompact_iUnion hL) hLK hK hKc hKf hKn hKV hKDis
      hMeet (hSub k) (hL (j k)) (hLc (j k)) (hLf (j k)) (hLn (j k)) A U W
    simpa only[one_div] using h
  obtain ⟨R,hR⟩:=actual_filled_cap_ring_coordinates A (hKc i) (hKf i) (hKn i)
  have hOutDom:A.D\A.C⊆physicalDomain A.D (fun k:Fin m=>A.H '' L (j k)):=by
    intro z hz
    refine ⟨hz.1,?_⟩
    intro he
    obtain ⟨k,hk⟩:=mem_iUnion.1 he
    exact hz.2 (A.HC ▸ image_mono ((hSub k).trans inter_subset_left) hk)
  obtain ⟨F,hF⟩:=actual_ring_outer_reversal A.Dopen A.Dbounded A.Ccompact A.CD R
  have hOnto:∀t:ℝ,t>0→∃O∈outerF A.D,O∩physicalDomain A.D (fun k:Fin m=>A.H '' L (j k))
      ⊆M.P none '' GeneralMultibrot.CanonicalQuadCore.S (min t (M.h none)):=by
    intro t ht
    obtain ⟨C,hC,hCc,hNear⟩:=M.exhaust.outer (min t (M.h none)) (lt_min ht (M.S.pos none))
    exact ⟨Cᶜ,⟨C,hC,hCc,subset_rfl⟩,fun z hz=>hNear ⟨hz.2,hz.1⟩⟩
  have hHeight:=actual_periodic_strip_lower_height R.chart.af.h_pos (M.S.af none) hOnto F.diff
    (fun z hz => hOutDom (F.maps hz)) F.period F.low
  rw[hR] at hHeight
  have hO:((M.h none)⁻¹≤A.h⁻¹):=(inv_le_inv₀ (M.S.pos none) A.U.af.h_pos).2 hHeight
  exact ⟨⟨fun k=>(hEach k).1,fun k=>(hEach k).2⟩,hO⟩

/-- A genuine record of the global profile provides the local upper
and outer scales once the exact lag comparison is in place. The
lower phase scale must come from the actual critical-wrap law. -/
theorem actual_lag_record_scales {p r m:ℕ}{V:Set ℂ}{K:Fin p→Set ℂ}{L:Fin r→Set ℂ}
    {i:Fin p}(j:Fin m→Fin r)(A:FilledEnd (physicalDomain V K) (K i))
    (G:MarkedSystem V L)(M:MarkedSystem A.D (fun k:Fin m=>A.H '' L (j k)))
    (hCmp:((∀k:Fin m,(G.h (some (j k)))⁻¹≤(M.h (some k))⁻¹)∧
      (∀k:Fin m,(M.h (some k))⁻¹≤(G.h (some (j k)))⁻¹+A.h⁻¹))∧(M.h none)⁻¹≤A.h⁻¹)
    {C:ℝ}{d:ℕ}(hGlobal:∀k:Fin m,C/(d:ℝ)≤(G.h (some (j k)))⁻¹∧(G.h (some (j k)))⁻¹≤C)
    (hOld:A.h⁻¹≤C):
    (∀k:Fin m,C/(d:ℝ)≤1/M.h (some k))∧1/M.h none≤C∧
      ∀k:Fin m,1/M.h (some k)≤2*C:=by
  refine ⟨fun k=>?_,?_,fun k=>?_⟩
  · simpa only[one_div] using ((hGlobal k).1.trans (hCmp.1.1 k))
  · simpa only[one_div] using hCmp.2.trans hOld
  · rw[one_div]
    linarith [(hCmp.1.2 k), (hGlobal k).2, hOld]

end GeneralMultibrot.ActualNormalizedFilledEnd
