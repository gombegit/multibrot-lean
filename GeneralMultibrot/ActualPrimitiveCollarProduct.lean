/- True semiclosed collar homeomorphism from actual periodic strip
with upper continuation. Continuity of both directions is obtained
from compact positive-height bands, not from inner local connectivity.
Recovered proof draft; fresh kernel validation pending. -/
module
public import GeneralMultibrot.ActualPrimitiveFullSemiClosedCollar
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped Classical
open GeneralMultibrot.ActualPrimitiveFullSemiClosedCollar
namespace GeneralMultibrot.ActualPrimitiveCollarProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 4200000

variable {W K:Set ℂ}(C:Collar W K)
variable (hW:IsOpen W)(hWb:Bornology.IsBounded W)(hK:IsCompact K)(hKW:K⊆W)
local notation "H" => ↥(Ioc (0:ℝ) 1)
local notation "B" => ↥(frontier W)
local notation "X" => ↥(closure W\K)

def angle (u:B):ℝ:=(C.outerOnto u u.2).choose
theorem angle_eq (u:B):C.rad ((angle C) u,1)=u:=(C.outerOnto u u.2).choose_spec

def map (x:H×B):ℂ:=C.rad ((angle C) x.2,x.1)

theorem map_eq (s:ℝ)(t:H):
    (map C) (t,⟨C.rad (s,1),C.outer s⟩)=C.rad (s,t):=by
  let u:B:=⟨C.rad (s,1),C.outer s⟩
  have he:C.rad ((angle C) u,1)=C.rad (s,1):=(angle_eq C) u
  obtain ⟨_,n,hn⟩:=C.fib _ _ 1 1 ⟨one_pos,le_rfl⟩ ⟨one_pos,le_rfl⟩ he
  change C.rad ((angle C) u,t)=C.rad (s,t)
  rw[hn,C.periodic _ _ t.2 n]

include hW hKW in
theorem actual_map_mem (x:H×B):(map C) x∈closure W\K:=by
  by_cases he:(x.1:ℝ)=1
  · change C.rad ((angle C) x.2,x.1)∈closure W\K
    rw[he,(angle_eq C)]
    exact ⟨x.2.2.1,fun hz=>x.2.2.2 (hW.interior_eq.symm▸hKW hz)⟩
  · have h:=C.interior ((angle C) x.2) x.1 ⟨x.1.2.1,lt_of_le_of_ne x.1.2.2 he⟩
    exact ⟨subset_closure h.1,h.2⟩

def toX(x:H×B):X:=⟨(map C) x,(actual_map_mem C) hW hKW x⟩

theorem actual_map_surjective:Surjective ((toX C) hW hKW):=by
  intro z
  by_cases hz:(z:ℂ)∈W
  · obtain ⟨s,t,ht,he⟩:=C.interiorOnto z ⟨hz,z.2.2⟩
    refine ⟨(⟨t,ht.1,ht.2.le⟩,⟨C.rad (s,1),C.outer s⟩),Subtype.ext ?_⟩
    exact ((map_eq C) s ⟨t,ht.1,ht.2.le⟩).trans he
  · have hB:(z:ℂ)∈frontier W:=⟨z.2.1,fun hi=>hz (interior_subset hi)⟩
    refine ⟨(⟨1,one_pos,le_rfl⟩,⟨z,hB⟩),Subtype.ext ((angle_eq C) _)⟩

theorem actual_map_injective:Injective ((toX C) hW hKW):=by
  intro x y he
  have hr:C.rad ((angle C) x.2,x.1)=C.rad ((angle C) y.2,y.1):=congrArg Subtype.val he
  obtain ⟨ht,n,hn⟩:=C.fib _ _ _ _ x.1.2 y.1.2 hr
  refine Prod.ext (Subtype.ext ht) (Subtype.ext ?_)
  have h:=C.periodic ((angle C) x.2) 1 ⟨one_pos,le_rfl⟩ n
  rw[←hn,(angle_eq C),(angle_eq C)] at h
  exact h.symm

/-- Every compact upper band has genuine continuous physical map. -/
theorem actual_map_upper_continuous {ε:ℝ}(hε:0<ε):
    Continuous (fun x:↥(Icc ε 1)×B=>(map C) (⟨x.1,hε.trans_le x.1.2.1,x.1.2.2⟩,x.2)):=by
  let D:=↥(Icc (0:ℝ) 1)×↥(Icc ε 1)
  let E:=↥(Icc ε 1)×B
  letI:CompactSpace ↥(Icc (0:ℝ) 1):=isCompact_iff_compactSpace.1 isCompact_Icc
  letI:CompactSpace ↥(Icc ε 1):=isCompact_iff_compactSpace.1 isCompact_Icc
  let q:D→E:=fun x=>(x.2,⟨C.rad (x.1,1),C.outer x.1⟩)
  have hB:Continuous (fun s:ℝ=>C.rad (s,1)):=C.cont.comp_continuous (by fun_prop) (fun s=>⟨mem_univ s,one_pos,le_rfl⟩)
  have hq:Continuous q:=continuous_snd.prodMk ((hB.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
  have hSur:Surjective q:=by
    intro x
    let s:=(angle C) x.2
    let u:=Int.fract s
    have hu:u∈Icc (0:ℝ) 1:=⟨Int.fract_nonneg s,(Int.fract_lt_one s).le⟩
    refine ⟨(⟨u,hu⟩,x.1),Prod.ext rfl (Subtype.ext ?_)⟩
    change C.rad (u,1)=x.2
    have he:u=s+(-(⌊s⌋:ℤ):ℤ):=by
      change s-(⌊s⌋:ℝ)=s+(-(⌊s⌋:ℤ):ℤ)
      push_cast;ring
    rw[he,C.periodic _ _ ⟨one_pos,le_rfl⟩,(angle_eq C)]
  let f:E→ℂ:=fun x=>(map C) (⟨x.1,hε.trans_le x.1.2.1,x.1.2.2⟩,x.2)
  have hqQ:=hq.isClosedMap.isQuotientMap hq hSur
  apply hqQ.continuous_iff.2
  have hEq:f∘q=fun x:D=>C.rad (x.1,x.2):=by
    funext x
    exact (map_eq C) _ _
  rw[hEq]
  have hPair:Continuous (fun x:D=>((x.1:ℝ),(x.2:ℝ))):=(continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  exact C.cont.comp_continuous hPair (fun x:D=>⟨mem_univ _,hε.trans_le x.2.2.1,x.2.2.2⟩)

theorem actual_map_continuous:Continuous (map C):=by
  rw[continuous_iff_continuousAt]
  intro x
  let ε:ℝ:=(x.1:ℝ)/2
  have hε:0<ε:=half_pos x.1.2.1
  let O:Set (H×B):={y|ε<(y.1:ℝ)}
  have hO:IsOpen O:=isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
  have hx:x∈O:=half_lt_self x.1.2.1
  let H₁:O→↥(Icc ε 1)×B:=fun y=>(⟨y.val.1,y.2.le,y.val.1.2.2⟩,y.val.2)
  have hH:Continuous H₁:=((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val)
  have hf:ContinuousOn (map C) O:=by
    apply continuousOn_iff_continuous_restrict.2
    exact ((actual_map_upper_continuous C) hε).comp hH
  exact hf.continuousAt (hO.mem_nhds hx)

include hK hWb in
theorem actual_map_proper:IsProperMap ((toX C) hW hKW):=by
  have hCont:Continuous ((toX C) hW hKW):=(actual_map_continuous C).subtype_mk _
  refine isProperMap_iff_isCompact_preimage.2 ⟨hCont,fun T hT=>?_⟩
  let S:Set ℂ:=Subtype.val '' T
  have hS:IsCompact S:=hT.image continuous_subtype_val
  have hSub:K⊆Sᶜ:=by
    intro z hz
    rintro ⟨w,hw,he⟩
    exact w.2.2 (he.symm▸hz)
  obtain ⟨δ,hδ,hLow⟩:=C.low Sᶜ hS.isClosed.isOpen_compl hSub
  let ε:=min δ 1
  have hε:0<ε:=lt_min hδ one_pos
  let A:Set (H×B):={x|ε≤(x.1:ℝ)}
  have hComp:IsCompact A:=by
    letI:CompactSpace ↥(Icc ε 1):=isCompact_iff_compactSpace.1 isCompact_Icc
    have hFc:IsCompact (frontier W):=isCompact_of_isClosed_isBounded isClosed_frontier (hWb.closure.subset frontier_subset_closure)
    letI:CompactSpace B:=isCompact_iff_compactSpace.1 hFc
    let g:↥(Icc ε 1)×B→H×B:=fun x=>(⟨x.1,hε.trans_le x.1.2.1,x.1.2.2⟩,x.2)
    have hg:Continuous g:=((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
    have hR:range g=A:=by
      ext x
      constructor
      · rintro ⟨y,rfl⟩;exact y.1.2.1
      · intro hx
        exact ⟨(⟨x.1,hx,x.1.2.2⟩,x.2),Prod.ext (Subtype.ext rfl) rfl⟩
    rw[←hR];exact isCompact_range hg
  refine hComp.of_isClosed_subset (hT.isClosed.preimage hCont) ?_
  intro x hx
  by_contra he
  have hlt:(x.1:ℝ)<ε:=lt_of_not_ge he
  have hw:=hLow ((angle C) x.2) x.1 ⟨x.1.2.1,hlt.trans_le (min_le_left _ _)⟩
  exact hw ⟨(toX C) hW hKW x,hx,rfl⟩

/-- Genuine physical product of positive radial interval and the true
outer contour, fixing that contour pointwise. -/
def actual_collar_product : H×B≃ₜX:=
  (Equiv.ofBijective ((toX C) hW hKW) ⟨(actual_map_injective C) hW hKW,(actual_map_surjective C) hW hKW⟩).toHomeomorphOfContinuousClosed
    ((actual_map_continuous C).subtype_mk _) ((actual_map_proper C) hW hWb hK hKW).isClosedMap

theorem actual_collar_product_outer(u:B):
    (((actual_collar_product C) hW hWb hK hKW (⟨1,one_pos,le_rfl⟩,u)):ℂ)=u:=(angle_eq C) u

end GeneralMultibrot.ActualPrimitiveCollarProduct
