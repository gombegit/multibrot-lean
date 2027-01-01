/-
Private general-degree Multibrot H4′. Real first-gap attachment
from ideal original lower tail and a literal flower-trivial
proper fine path. No physical point at the ideal start is used.
-/
module
public import GeneralMultibrot.ActualDLProperFineGapCollar

@[expose] public section
open Set Filter Topology Complex Function Metric unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum (ProperIdealPath)
noncomputable section
namespace GeneralMultibrot.ActualDLAttachedPrefixLabels
set_option maxHeartbeats 2000000

/-- Half-open true original gap: the actual initial old collar
component is known only for all sufficiently small positive
parameters. A genuine proper fine lower-lower path supplies a
positive low truncation there, and a terminal low truncation at
the finite old contact. The result is the exact attached component. -/
theorem actual_ideal_first_proper_gap_same_collar {X Y:Type*}
    [TopologicalSpace X][TopologicalSpace Y]
    {p:X→Y}(hp:IsCoveringMap p){O:Set Y}(hO:IsOpen O)
    {x:X}{α:I→X}(hα:ContinuousOn α (Ioc (0:I) 1))(hy:p (α 1)∈O)
    (hIni:∃δ>0,∀r∈Ioo (0:I) 1,(r:ℝ)<δ→α r∈connectedComponentIn (p⁻¹'O) x)
    {h:ℝ}{J K:Set ℝ}(β:ProperIdealPath h 0 0 J K)
    {P:ℂ→Y}(hP:ContinuousOn P (S h))
    (hRel:∀t∈Ioo (0:I) 1,p (α t)=P (β.path t))
    {ε:ℝ}(hε:0<ε)(hLow:∀z∈S h,z.im<ε→P z∈O):
    α 1∈connectedComponentIn (p⁻¹' O) x:=by
  obtain ⟨δ,hδ,hIni⟩:=hIni
  let W:Set I:=(Complex.im∘β.path)⁻¹'Iio ε
  have hW:IsOpen W:=isOpen_Iio.preimage (continuous_im.comp β.path.continuous)
  have hW0:(0:I)∈W:=by simpa [W,β.start.2] using hε
  have hW1:(1:I)∈W:=by simpa [W,β.finish.2] using hε
  obtain ⟨a,ha,haW⟩:=Metric.mem_nhds_iff.mp (hW.mem_nhds hW0)
  have hαO:(p∘α)⁻¹'O∈𝓝[Ioc (0:I) 1] (1:I):=
    ((hp.continuous.continuousOn.comp hα (mapsTo_univ _ _)).continuousWithinAt
      (show (1:I)∈Ioc (0:I) 1 from ⟨by norm_num,le_rfl⟩)).eventually (hO.mem_nhds hy)
  have hWT:W∩(p∘α)⁻¹'O∈𝓝[Ioc (0:I) 1] (1:I):=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hW1)) hαO
  obtain ⟨V,hV,hVT⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hWT
  obtain ⟨b,hb,hbV⟩:=Metric.mem_nhds_iff.mp hV
  let u:=min (min a δ) (1/4:ℝ)/2
  let v:=min b (1/4:ℝ)/2
  have hu:0<u:=half_pos (lt_min (lt_min ha hδ) (by norm_num))
  have hv:0<v:=half_pos (lt_min hb (by norm_num))
  have hua:u<a:=by dsimp [u];linarith [min_le_left (min a δ) (1/4:ℝ),min_le_left a δ]
  have huδ:u<δ:=by dsimp [u];linarith [min_le_left (min a δ) (1/4:ℝ),min_le_right a δ]
  have hvb:v<b:=by dsimp [v];linarith [min_le_left b (1/4:ℝ)]
  have hu4:u≤1/8:=by dsimp [u];linarith [min_le_right (min a δ) (1/4:ℝ)]
  have hv4:v≤1/8:=by dsimp [v];linarith [min_le_right b (1/4:ℝ)]
  let s:I:=⟨u,hu.le,by linarith⟩
  let t:I:=⟨1-v,by linarith,by linarith⟩
  have hs:s∈Ioo (0:I) 1:=⟨hu,by change u<1;linarith⟩
  have ht:t∈Ioo (0:I) 1:=⟨by change 0<1-v;linarith,by change 1-v<1;linarith⟩
  have hst:s<t:=by change u<1-v;linarith
  have hsW:s∈W:=by
    apply haW;rw [mem_ball]
    change dist u (0:ℝ)<a
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg hu.le]
  have htW:∀r∈Icc t (1:I),r∈W∩(p∘α)⁻¹'O:=by
    intro r hr
    apply hVT
    refine ⟨hbV ?_,⟨ht.1.trans_le hr.1,hr.2⟩⟩
    rw [mem_ball]
    change dist (r:ℝ) (1:ℝ)<b
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr r.2.2)]
    have hr' : 1-v≤(r:ℝ):=hr.1
    linarith
  let a₀:S h:=⟨β.path s,β.interior s hs⟩
  let b₀:S h:=⟨β.path t,β.interior t ht⟩
  haveI : ContractibleSpace (S h):=
    (GeneralMultibrot.CanonicalStripAutomorphism.convex_S h).contractibleSpace ⟨a₀,a₀.2⟩
  let L:Set (S h):=Subtype.val⁻¹'{z:ℂ|z.im<ε}
  have hC:Convex ℝ (S h∩{z:ℂ|z.im<ε}):=
    (GeneralMultibrot.CanonicalStripAutomorphism.convex_S h).inter
      ((convex_Iio ε).linear_preimage Complex.imLm)
  have hLC:IsPathConnected (S h∩{z:ℂ|z.im<ε}):=
    hC.isPathConnected ⟨a₀,a₀.2,hsW⟩
  have hEq:(Subtype.val:S h→ℂ)⁻¹'(S h∩{z:ℂ|z.im<ε})=L:=by
    ext z;exact ⟨fun hz=>hz.2,fun hz=>⟨z.2,hz⟩⟩
  have hL:IsPathConnected L:=hEq ▸ hLC.preimage_coe inter_subset_left
  let βP:Path (β.path 0) (β.path 1):=⟨β.path,rfl,rfl⟩
  have hJ:∀r∈Icc s t,r∈Ioo (0:I) 1:=fun r hr=>⟨hs.1.trans_le hr.1,hr.2.trans_lt ht.2⟩
  have hMid:∀r:I,(βP.subpath s t) r∈S h:=
    Path.subpath_apply_mem (fun r hr=>β.interior r (hJ r hr))
      ⟨le_rfl,hst.le⟩ ⟨hst.le,le_rfl⟩
  let βmid:Path a₀ b₀:=(βP.subpath s t).codRestrict hMid
  let Q:S h→Y:=fun z=>P z
  have hQ:Continuous Q:=continuousOn_iff_continuous_domRestrict.mp hP
  have hMidCont:Continuous (α∘Icc.convexComb s t):=
    hα.comp_continuous (Icc.continuous_convexComb s t) (fun r=>
      ⟨hs.1.trans_le (Icc.le_convexComb hst.le r),(Icc.convexComb_le hst.le r).trans t.2.2⟩)
  let mid:Path (α s) (α t):=⟨⟨_,hMidCont⟩,by simp,by simp⟩
  have hPostCont:Continuous (α∘Icc.convexComb t 1):=
    hα.comp_continuous (Icc.continuous_convexComb t 1) (fun r=>
      ⟨ht.1.trans_le (Icc.le_convexComb t.2.2 r),Icc.convexComb_le t.2.2 r⟩)
  let post:Path (α t) (α 1):=⟨⟨_,hPostCont⟩,by simp,by simp⟩
  have hmidRel:∀r:I,p (mid r)=Q (βmid r):=by
    intro r
    change p (mid r)=P (↑(βmid r):ℂ)
    rw [show βmid=(βP.subpath s t).codRestrict hMid from rfl,Path.codRestrict_coe]
    try simp only [Path.coe_subpath,Function.comp_apply]
    change p (α (Icc.convexComb s t r))=P (β.path (Icc.convexComb s t r))
    exact hRel _ (hJ _ ⟨Icc.le_convexComb hst.le r,Icc.convexComb_le hst.le r⟩)
  have hpost:∀r:I,p (post r)∈O:=by
    intro r
    exact (htW _ ⟨Icc.le_convexComb t.2.2 r,Icc.convexComb_le t.2.2 r⟩).2
  exact actual_first_trivial_fine_gap_same_collar hp hQ hL
    (fun z hz=>hLow z z.2 hz) (hIni s hs huδ) mid post hpost
    βmid hsW (htW t ⟨le_rfl,t.2.2⟩).1 hmidRel

end GeneralMultibrot.ActualDLAttachedPrefixLabels
