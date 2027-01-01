/-  The same finite simultaneous clamp supplies (1) an actual
relative homotopy of a full path outside every root bush to the
exterior of all root rims, and (2) reflection of whole
nonabelian relative classes from the finite marked punctured
plane. In both cases the exterior endpoints are fixed. -/
module
public import GeneralMultibrot.ActualB13FiniteMultiRootClamp
public import GeneralMultibrot.ActualB13LandedPathClassOperations
public import GeneralMultibrot.ActualB13SameDiskCapClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualDLFiniteOldHoleClamp
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4300000
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_multi_root_clamp_full_path
    {p:ℕ}{L:Set ℂ}{K:Fin p→Set ℂ}
    (C:OldClamp univ L K)(hL:L⊆⋃i,K i)
    (hNot:∀z∈(univ:Set ℂ)\L,∀i,C.r z∉C.D i)
    (hFix:∀z,(∀i,z∉C.D i)→C.r z=z)
    (hHomFix:∀t:I,∀z:↥((univ:Set ℂ)\⋃i,K i),(∀i,(z:ℂ)∉C.D i)→C.hom (t,z)=z)
    {a b:ℂ}{g:ℝ→ℂ}
    (G:FullPath ((univ:Set ℂ)\⋃i,K i) a b g)
    (ha:∀i,a∉C.D i)(hb:∀i,b∉C.D i):
    FullPath ((univ:Set ℂ)\⋃i,C.D i) a b (C.r∘g)∧
    Lnd ((univ:Set ℂ)\⋃i,K i) g (C.r∘g):=by
  let Y:=(univ:Set ℂ)\⋃i,K i
  have hY:Y⊆(univ:Set ℂ)\L:=fun z hz=>⟨trivial,fun h=>hz.2 (hL h)⟩
  have hG:FullPath ((univ:Set ℂ)\⋃i,C.D i) a b (C.r∘g):=by
    refine ⟨C.continuous.comp G.1 (fun t ht=>hY (G.2.1 ht)),?_,?_,?_⟩
    · intro t ht
      refine ⟨trivial,?_⟩
      intro h
      obtain ⟨i,hi⟩:=mem_iUnion.1 h
      exact hNot _ (hY (G.2.1 ht)) i hi
    · change C.r (g 0)=a;rw[G.2.2.1,hFix a ha]
    · change C.r (g 1)=b;rw[G.2.2.2,hFix b hb]
  let HH:ℝ×ℝ→ℂ:=fun z=>if hz:z∈I₁×ˢI₁ then
    (C.hom (⟨z.1,hz.1⟩,⟨g z.2,G.2.1 hz.2⟩):ℂ) else 0
  have hH(z:ℝ×ℝ)(hz:z∈I₁×ˢI₁):
      HH z=(C.hom (⟨z.1,hz.1⟩,⟨g z.2,G.2.1 hz.2⟩):ℂ):=dif_pos hz
  have hC:ContinuousOn HH (I₁×ˢI₁):=by
    apply continuousOn_iff_continuous_restrict.2
    let t:↥(I₁×ˢI₁)→I:=fun z=>⟨z.val.1,z.2.1⟩
    let q:↥(I₁×ˢI₁)→↥Y:=fun z=>⟨g z.val.2,G.2.1 z.2.2⟩
    have ht:Continuous t:=(continuous_fst.comp continuous_subtype_val).subtype_mk _
    have hq:Continuous q:=(G.1.comp_continuous (continuous_snd.comp continuous_subtype_val) (fun z=>z.2.2)).subtype_mk _
    have h:=continuous_subtype_val.comp (C.hom.continuous.comp (ht.prodMk hq))
    convert h using 1
    ext z
    exact hH z.val z.2
  refine ⟨hG,⟨HH,hC,?_,?_,?_⟩⟩
  · intro z hz
    rw[hH z ⟨hz.1,landed_sub hz.2⟩]
    exact (C.hom (⟨z.1,hz.1⟩,⟨g z.2,G.2.1 (landed_sub hz.2)⟩)).2
  · intro t ht
    let z:↥((univ:Set ℂ)\⋃i,K i):=⟨g t,G.2.1 ht⟩
    exact ⟨(hH (0,t) ⟨zI,ht⟩).trans (congrArg Subtype.val (C.zero z)),
      (hH (1,t) ⟨oI,ht⟩).trans (C.one z)⟩
  · intro s hs
    have ha':∀i,g 0∉C.D i:=by rw[G.2.2.1];exact ha
    have hb':∀i,g 1∉C.D i:=by rw[G.2.2.2];exact hb
    rw[hH (s,0) ⟨hs,zI⟩,hH (s,1) ⟨hs,oI⟩,hHomFix _ _ ha',hHomFix _ _ hb']
    exact ⟨rfl,rfl⟩

theorem actual_multi_root_retract_relative_class
    {p:ℕ}{L:Set ℂ}{K:Fin p→Set ℂ}
    (C:OldClamp univ L K)(hL:L⊆⋃i,K i)
    (hNot:∀z∈(univ:Set ℂ)\L,∀i,C.r z∉C.D i)
    (hFix:∀z,(∀i,z∉C.D i)→C.r z=z)
    {a b:ℂ}{g h:ℝ→ℂ}
    (G:FullPath ((univ:Set ℂ)\⋃i,C.D i) a b g)
    (H:FullPath ((univ:Set ℂ)\⋃i,C.D i) a b h)
    (hC:Lnd Lᶜ g h):
    Lnd ((univ:Set ℂ)\⋃i,C.D i) g h:=by
  have hMaps:MapsTo C.r ((univ:Set ℂ)\L) ((univ:Set ℂ)\⋃i,C.D i):=by
    intro z hz
    refine ⟨trivial,?_⟩
    intro he
    obtain ⟨i,hi⟩:=mem_iUnion.1 he
    exact hNot z hz i hi
  have hS:((univ:Set ℂ)\⋃i,C.D i)⊆Lᶜ:=by
    intro z hz hBad
    obtain ⟨i,hi⟩:=mem_iUnion.1 (hL hBad)
    exact hz.2 (mem_iUnion.2 ⟨i,C.KD i hi⟩)
  have hV:((univ:Set ℂ)\L)=Lᶜ:=by ext z;simp
  have hC':Lnd ((univ:Set ℂ)\L) g h:=by rwa[hV]
  have h:=hC'.compOn C.continuous (fun _ =>id) (by rw[hV];exact hS (G.2.1 oI)) hMaps
  exact h.congr
    (fun t ht=>hFix _ (fun i hi=>(G.2.1 ht).2 (mem_iUnion.2 ⟨i,hi⟩)))
    (fun t ht=>hFix _ (fun i hi=>(H.2.1 ht).2 (mem_iUnion.2 ⟨i,hi⟩)))

end GeneralMultibrot.ActualNormalizedFilledEnd
