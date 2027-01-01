/-
Concrete compact landed ray stubs at height one. The complement
components of their union with the actual equipotential are
characterized by all anchored same-vertex pair cuts, using the
already verified finite Janiszewski criterion.
-/
module
public import GeneralMultibrot.ActualAnchoredFinitePairCuts
public import GeneralMultibrot.ActualIntrinsicSameSide

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ExteriorCovering GeneralMultibrot.JuliaConnectivity
open GeneralMultibrot.ActualAnchoredFinitePairCuts GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRationalFibers
namespace GeneralMultibrot.ActualCompactRayGraphPairCriterion
set_option maxHeartbeats 3200000

def stub {d:ℕ} (hd:2≤d) (c u z:ℂ):Set ℂ:=
  extendLanding (rayPt (fun p=>globalChi d hd p.1 p.2) c u) z '' Icc 0 1

theorem stub_compact_preconnected {d:ℕ} (hd:2≤d) {c u z:ℂ} (hc:c∈multibrotSet d) (hu:‖u‖=1)
    (hL:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z)):
    IsCompact (stub hd c u z)∧IsPreconnected (stub hd c u z):=by
  have hC:=continuous_extendLanding (continuousOn_ray hd (globalChart d hd) hc hu) hL
  exact ⟨isCompact_Icc.image hC,isPreconnected_Icc.image _ hC.continuousOn⟩

theorem stub_landing_mem {d:ℕ} (hd:2≤d) (c u z:ℂ):z∈stub hd c u z:=
  ⟨0,⟨le_rfl,zero_le_one⟩,by simp [extendLanding]⟩

theorem stub_outer_touches {d:ℕ} (hd:2≤d) {c u z:ℂ} (hc:c∈multibrotSet d) (hu:‖u‖=1):
    ({w|greenPotential d c w=1}∩stub hd c u z).Nonempty:=by
  let p:=rayPt (fun p=>globalChi d hd p.1 p.2) c u 1
  refine ⟨p,ray_green hd (globalChart d hd) hc hu one_pos,1,⟨zero_le_one,le_rfl⟩,?_⟩
  simp [extendLanding,p]

/-- Distinct genuine unit phases have positive Green tails disjoint;
the compact arms share at most their common actual landing point. -/
theorem stub_inter_subset_landing {d:ℕ} (hd:2≤d) {c u v x y:ℂ}
    (hc:c∈multibrotSet d) (hu:‖u‖=1) (hv:‖v‖=1) (hne:u≠v)
    (huL:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 x))
    (hvL:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>] 0) (𝓝 y)) :
    stub hd c u x∩stub hd c v y⊆({x}∩{y}):=by
  have hxK:= (isClosed_filledJuliaSet hd c).frontier_subset (landing_mem_boundary hd (globalChart d hd) hc hu huL)
  have hyK:= (isClosed_filledJuliaSet hd c).frontier_subset (landing_mem_boundary hd (globalChart d hd) hc hv hvL)
  rintro p ⟨⟨t,ht,htp⟩,⟨s,hs,hsp⟩⟩
  rcases ht.1.eq_or_lt with ht0|htP <;> rcases hs.1.eq_or_lt with hs0|hsP
  · have hPt:x=p:=by rw [←htp,←ht0];simp [extendLanding]
    have hPs:y=p:=by rw [←hsp,←hs0];simp [extendLanding]
    exact ⟨hPt.symm,hPs.symm⟩
  · have hPt:x=p:=by rw [←htp,←ht0];simp [extendLanding]
    have hPs:rayPt (fun p=>globalChi d hd p.1 p.2) c v s=p:=by simpa [extendLanding,hsP] using hsp
    exact False.elim (ray_not_mem_filledJulia hd (globalChart d hd) hc hv hsP (hPs.symm ▸ hPt ▸ hxK))
  · have hPt:rayPt (fun p=>globalChi d hd p.1 p.2) c u t=p:=by simpa [extendLanding,htP] using htp
    have hPs:y=p:=by rw [←hsp,←hs0];simp [extendLanding]
    exact False.elim (ray_not_mem_filledJulia hd (globalChart d hd) hc hu htP (hPt.symm ▸ hPs ▸ hyK))
  · have hPt:rayPt (fun p=>globalChi d hd p.1 p.2) c u t=p:=by simpa [extendLanding,htP] using htp
    have hPs:rayPt (fun p=>globalChi d hd p.1 p.2) c v s=p:=by simpa [extendLanding,hsP] using hsp
    have hts:t=s:=(ray_green hd (globalChart d hd) hc hu htP).symm.trans
      (hPt ▸ hPs.symm ▸ ray_green hd (globalChart d hd) hc hv hsP)
    have hΦ:=congrArg (globalPhi d hd c) (hPt.trans hPs.symm)
    rw [ray_phi hd (globalChart d hd) hc hu htP,ray_phi hd (globalChart d hd) hc hv hsP,hts] at hΦ
    exact False.elim (hne (mul_left_cancel₀ (by exact_mod_cast (Real.exp_ne_zero s)) hΦ))

def pairCompact {d:ℕ} (hd:2≤d) (c u v z:ℂ):Set ℂ:=
  {w|greenPotential d c w=1}∪(stub hd c u z∪stub hd c v z)

def finiteCompactGraph {ι:Type*} {d:ℕ} (hd:2≤d) (c:ℂ) (u z:ι→ℂ):Set ℂ:=
  {w|greenPotential d c w=1}∪⋃i:ι,stub hd c (u i) (z i)

/-- Genuine physical graph component criterion from anchored pair
cuts. Each star has active nontrivial pairs joining its chosen
anchor to every other arm; every selected ray appears in some pair. -/
theorem actual_compact_graph_same_component_iff {ι:Type*} {d:ℕ} (hd:2≤d)
    {c:ℂ} (hc:c∈multibrotSet d) (u z:ι→ℂ) (hU:∀i,‖u i‖=1) (hInj:Injective u)
    (hL:∀i,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u i)) (𝓝[>] 0) (𝓝 (z i)))
    (base:ι→ι) (hBase:∀i,z (base i)=z i)
    (hSameBase:∀i j,z i=z j→base i=base j)
    (s:Finset ι) (hs:s.Nonempty)
    (hCover:∀i,i∈s∨∃j∈s,base j=i) {a b:ℂ}:
    b∈connectedComponentIn (finiteCompactGraph hd c u z)ᶜ a↔
      ∀i∈s,b∈connectedComponentIn (pairCompact hd c (u i) (u (base i)) (z i))ᶜ a:=by
  classical
  let R:Set ℂ:={w|greenPotential d c w=1}
  let E (i:ι):Set ℂ:=stub hd c (u i) (z i)
  let C (i:ι):Set ℂ:=R∪(E i∪E (base i))
  have hRc:IsCompact R:=isCompact_greenLevel hd c 1
  have hRp:IsPreconnected R:=(greenLevel_connected_of_globalChart (globalChart d hd) c
    (show greenPotential d c 0<1 from by rw [greenPotential_zero_of_mem hd hc];norm_num)).isPreconnected
  have hRN:R.Nonempty:= (greenLevel_connected_of_globalChart (globalChart d hd) c
    (show greenPotential d c 0<1 from by rw [greenPotential_zero_of_mem hd hc];norm_num)).nonempty
  obtain ⟨x,hx⟩:=hRN
  have hC(i:ι):IsCompact (C i):=hRc.union ((stub_compact_preconnected hd hc (hU i) (hL i)).1.union
    (stub_compact_preconnected hd hc (hU (base i)) (hL (base i))).1)
  have hI(i j:ι):IsPreconnected (C i∩C j):=
    actual_anchored_pair_intersection E z base R hRp
      (fun i=>(stub_compact_preconnected hd hc (hU i) (hL i)).2)
      (fun i=>stub_outer_touches hd hc (hU i)) (fun i=>stub_landing_mem hd c (u i) (z i))
      hBase hSameBase (fun i j hne=>stub_inter_subset_landing hd hc (hU i) (hU j) (fun h=>hne (hInj h)) (hL i) (hL j)) i j
  have hGraph:finiteCompactGraph hd c u z=⋃i∈s,C i:=by
    ext w
    constructor
    · rintro (hwR|hwE)
      · obtain ⟨i,hi⟩:=hs
        exact mem_iUnion₂.2 ⟨i,hi,Or.inl hwR⟩
      · obtain ⟨i,hi⟩:=mem_iUnion.1 hwE
        rcases hCover i with h|⟨j,hj,he⟩
        · exact mem_iUnion₂.2 ⟨i,h,Or.inr (Or.inl hi)⟩
        · exact mem_iUnion₂.2 ⟨j,hj,Or.inr (Or.inr (he.symm ▸ hi))⟩
    · intro h
      obtain ⟨i,hi,hwR|hwE|hwE⟩:=mem_iUnion₂.1 h
      · exact Or.inl hwR
      · exact Or.inr (mem_iUnion.2 ⟨i,hwE⟩)
      · exact Or.inr (mem_iUnion.2 ⟨base i,hwE⟩)
  have hPair(i:ι):pairCompact hd c (u i) (u (base i)) (z i)=C i:=by
    dsimp [pairCompact,C,E,R]
    rw [hBase]
  rw [hGraph]
  simpa only [hPair] using finite_cut_union_same_component_iff s C
    (fun i _=>hC i) (x:=x) (fun i _=>Or.inl hx) (fun i _ j _=>hI i j) (z:=a) (w:=b)

end GeneralMultibrot.ActualCompactRayGraphPairCriterion
