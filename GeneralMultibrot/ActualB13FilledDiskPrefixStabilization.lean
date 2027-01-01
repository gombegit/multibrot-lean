/- SOURCE ONLY. Past the finite real prefix horizon, one
filled normalized disk sees at most its own single prefix
mark. Other marked flowers are excluded by the actual
FilledEnd exterior map. No claim the physical old puzzle
cell is a cyclic multipuncture domain. -/
module
public import GeneralMultibrot.ActualB13RankedPartialBridgeActualAssembly
public import GeneralMultibrot.ActualB13OnePunctureLandingClass
public import GeneralMultibrot.ActualB13PhaseHostData
public import GeneralMultibrot.ActualB13TowerTerminalGeometry
public import GeneralMultibrot.ActualB13FullOrbitAvoidance
public import GeneralMultibrot.ActualB13PhysicalRankChainClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPhaseAGlobalStarWidths (flowerComplement)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 5000000

/-- An approach to a compact normalized child hole, together
with convergence of its physical projection to a point having
just one preimage in that hole, gives the exact normalized
point limit. No boundary extension of a global Riemann map. -/
theorem actual_compact_hole_point_limit {Z U:Set ℂ}(hZ:IsCompact Z)(hU:IsOpen U)
    (hZU:Z⊆U){φ:ℂ→ℂ}(hφ:ContinuousOn φ U){x y:ℂ}(hy:y∈Z)
    (hyφ:φ y=x)(hUnique:∀z∈Z,φ z=x→z=y)
    {F:Filter ℝ}{g:ℝ→ℂ}
    (hNear:∀O:Set ℂ,IsOpen O→Z⊆O→∀ᶠ t in F,g t∈O)
    (hLand:Tendsto (φ∘g) F (𝓝 x)):Tendsto g F (𝓝 y):=by
  rw[tendsto_def]
  intro W hW
  obtain ⟨V,hVW,hVo,hyV⟩:=_root_.mem_nhds_iff.1 hW
  let K:=Z\V
  have hK:IsCompact K:=hZ.diff hVo
  have hI:IsCompact (φ '' K):=hK.image_of_continuousOn (hφ.mono (sdiff_subset.trans hZU))
  have hxK:x∉φ ''K:=by
    rintro ⟨z,hz,he⟩
    exact hz.2 (hUnique z hz.1 he ▸ hyV)
  obtain ⟨δ,hδ,hB⟩:=Metric.isOpen_iff.1 hI.isClosed.isOpen_compl x hxK
  let O:=V∪(U∩φ⁻¹'{w:ℂ|δ/2<dist w x})
  have hX:IsOpen {w:ℂ|δ/2<dist w x}:=isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hO:IsOpen O:=hVo.union (hφ.isOpen_inter_preimage hU hX)
  have hZO:Z⊆O:=by
    intro z hz
    by_cases h:z∈V
    · exact Or.inl h
    · have hf:φ z∈φ '' K:=⟨z,⟨hz,h⟩,rfl⟩
      have hDist:δ≤dist (φ z) x:=le_of_not_gt (fun he=>hB he hf)
      exact Or.inr ⟨hZU hz,(half_lt_self hδ).trans_le hDist⟩
  filter_upwards[hNear O hO hZO,hLand.eventually (ball_mem_nhds x (half_pos hδ))] with t ht hL
  rcases ht with h|h
  · exact hVW h
  · exact False.elim ((not_lt_of_ge h.2.le) hL)

/-- Actual normalized disk projection has at most its own
single old-prefix mark, with exact unique normalized lift. -/
theorem actual_filled_disk_prefix_unique
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B m H C:ℝ}
    {T:Tower hd c b B}(hc:c∈RepellingInfinite d)(n:ℕ)(i:Fin (T.p n))
    (W:B8PhaseData T n i m H C){M:ℕ}(hM:M≤T.p n):
    let w:=criticalOrbit d c (i.val+1)
    let v:=W.D.ψ (W.A.H w)
    v∈𝔻∧W.σ v=w∧
      ∀z∈𝔻,W.σ z∈finitePostcritical d c M→z=v:=by
  intro w v
  have hw:w∈T.K n i:=actual_tower_prefix_point_mem_own_flower T n i
  have hHw:W.A.H w∈W.A.C:=W.A.HC ▸ mem_image_of_mem _ hw
  have hv:v∈𝔻:=W.D.ψb.mapsTo (W.A.CD hHw)
  have hvW:W.σ v=w:=by
    change W.A.Q (W.D.φ (W.D.ψ (W.A.H w)))=w
    rw[W.D.left _ (W.A.CD hHw)]
    exact W.A.QH (W.A.KV hw)
  refine ⟨hv,hvW,?_⟩
  intro z hz hzP
  let u:=W.D.φ z
  have hu:u∈W.A.D:=W.D.φb.mapsTo hz
  have huC:u∈W.A.C:=by
    by_contra h
    have hExt:W.σ z∈flowerComplement (T.L (n+1)) 1:=W.A.exterior ⟨hu,h⟩
    have hOrbit:W.σ z∈positivePostcritical d c:=finitePostcritical_subset_positive d c M hzP
    have hUnion:W.σ z∈⋃j:Fin (T.p n),T.K n j:=
      actual_positive_postcritical_in_flowers hd (T.p_pos n)
        (show 0<T.q n by have:= (T.qBound n).1;omega) (T.L (n+1)) (T.G (n+1)) hOrbit
    exact hExt.2 hUnion
  have hPhys:W.σ z∈T.K n i:=W.A.Qcap.mapsTo huC
  have hSub:finitePostcritical d c M⊆finitePostcritical d c (T.p n):=by
    rintro _ ⟨k,hk,rfl⟩;exact ⟨k,⟨hk.1,hk.2.trans hM⟩,rfl⟩
  have hCell:=actual_tower_terminal_cell_sole_prefix T hc n i
  have hwEq:W.σ z=w:=by
    have h:W.σ z∈towerTerminalCell T n i∩finitePostcritical d c (T.p n):=
      ⟨actual_tower_terminal_flower_in_cell T hc n i hPhys,hSub hzP⟩
    rw[hCell] at h
    exact mem_singleton_iff.1 h
  have huEq:u=W.A.H w:=W.A.Qcap.injOn huC hHw (hwEq.trans (W.A.QH (W.A.KV hw)).symm)
  have e:W.D.ψ u=z:=W.D.right _ hz
  exact e.symm.trans (congrArg W.D.ψ huEq)

/-- The actual immediate refined cell belongs to its true
coarse host, by monotonicity of the complete marked cuts
and their COMMON physical child-flower point. -/
theorem actual_refined_terminal_cell_subset {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):
    towerTerminalCell T (n+1) (T.child n i j)⊆towerTerminalCell T n i:=by
  let X:=marks d c T.p₀ T.q T.y T.X₀ n
  let X':=marks d c T.p₀ T.q T.y T.X₀ (n+1)
  have hX:X⊆X':=by change X⊆X∪_;exact subset_union_left
  have hCut:oldCuts d hd c X⊆oldCuts d hd c X':=by
    intro z hz
    obtain ⟨x,hx,h⟩:=mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨x,hX hx,h⟩
  let y:=criticalOrbit d c ((T.child n i j).val+1)
  have hy:y∈T.K (n+1) (T.child n i j):=actual_tower_prefix_point_mem_own_flower T (n+1) _
  have hOld:y∈towerTerminalCell T n i:=actual_tower_terminal_flower_in_cell T hc n i (T.child_subset hc n i j hy)
  have hNew:y∈towerTerminalCell T (n+1) (T.child n i j):=actual_tower_terminal_flower_in_cell T hc (n+1) _ hy
  have hDom:(truncatedCuts d hd c X' 1)ᶜ⊆(truncatedCuts d hd c X 1)ᶜ:=
    compl_subset_compl.2 (union_subset_union hCut subset_rfl)
  have hSub:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hNew
    ((connectedComponentIn_subset _ _).trans hDom)
  rw[show towerTerminalCell T n i=connectedComponentIn (truncatedCuts d hd c X 1)ᶜ y from connectedComponentIn_eq hOld]
  exact hSub

/-- Exact normalized parent endpoint of a proper partial cap
known to approach its selected true lower child end. The
whole child hole is compact inside the normalized disk. -/
theorem actual_B8_normalized_child_approach_point
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B m H C:ℝ}
    {T:Tower hd c b B}(hc:c∈RepellingInfinite d){n:ℕ}{i:Fin (T.p n)}
    (W:B8PhaseData T n i m H C)(j:Fin (T.q n))
    {x:ℂ}(hx:x∈T.K (n+1) (T.child n i j))
    {ζ:ℝ→ℂ}{F:Filter ℝ}
    (hζ:∀ᶠ t in F,ζ t∈𝔻)
    (hLow:∀ε>0,∀ᶠ t in F,((W.g j).T (ζ t)).im<ε)
    (hLand:Tendsto (W.Φ∘ζ) F (𝓝 x)):
    Tendsto (W.p∘ζ) F (𝓝 (W.D.ψ (W.A.H x))) :=by
  let Z:=W.Z j
  let y:=W.D.ψ (W.A.H x)
  have hZK:W.A.H '' T.K (n+1) (T.child n i j)⊆W.A.C:=by
    rw[←W.A.HC];exact image_mono (T.child_subset hc n i j)
  have hZ:IsCompact Z:=((T.flower_geometry hc (n+1) (T.child n i j)).1.image
    W.A.H.continuous).image_of_continuousOn (W.D.ψd.continuousOn.mono (hZK.trans W.A.CD))
  have hZD:Z⊆𝔻:=(W.Z_X hc j).trans W.X_D
  have hy:y∈Z:=mem_image_of_mem _ (mem_image_of_mem _ hx)
  have hσ:ContinuousOn W.σ 𝔻:=W.A.Qdiff.continuousOn.comp W.D.φd.continuousOn W.D.φb.mapsTo
  have hPoint:∀z∈Z,W.σ z=x→z=y:=by
    intro z hz he
    obtain ⟨u,⟨v,hv,rfl⟩,rfl⟩:=hz
    have hV:=T.child_subset hc n i j hv
    have hHv:W.A.H v∈W.A.C:=W.A.HC ▸ mem_image_of_mem _ hV
    change W.A.Q (W.D.φ (W.D.ψ (W.A.H v)))=x at he
    rw[W.D.left _ (W.A.CD hHv)] at he
    have hq:W.A.Q (W.A.H v)=v:=W.A.QH (W.A.KV hV)
    rw [hq] at he
    simp[y,he]
  have hyP:W.σ y=x:=by
    change W.A.Q (W.D.φ (W.D.ψ (W.A.H x)))=x
    have hH:=W.A.HC ▸ mem_image_of_mem W.A.H (T.child_subset hc n i j hx)
    rw[W.D.left _ (W.A.CD hH)]
    exact W.A.QH (W.A.KV (T.child_subset hc n i j hx))
  have hNear:∀O:Set ℂ,IsOpen O→Z⊆O→∀ᶠ t in F,(W.p∘ζ) t∈O:=by
    intro O hO hZO
    obtain ⟨ε,hε,hMap⟩:=(W.childEnd j).af.low O (hO.mem_nhdsSet.2 hZO)
    filter_upwards[hζ,hLow ε hε] with t ht hLt
    have hT:((W.g j).T (ζ t))∈CanonicalQuadCore.S (W.childH j):=(W.g j).maps ht
    change W.p (ζ t)∈O
    rw[←(W.g j).proj _ ht]
    exact hMap _ hT hLt
  exact actual_compact_hole_point_limit hZ isOpen_ball hZD hσ hy hyP hPoint hNear hLand

/-- A one-puncture homotopy can be pushed through a regular
filled projection even when that projection is not globally
injective. Only the exact unique preimage of the finite
prefix mark is used. -/
theorem actual_filled_disk_one_prefix_landed_class
    {P:Set ℂ}{φ:ℂ→ℂ}(hφ:ContinuousOn φ 𝔻)
    {a b:ℂ}(ha:a∈𝔻)(hb:b∈𝔻)
    (hNo:∀z∈𝔻,φ z∈P→z=b)
    {g h:ℝ→ℂ}(G:LandedPath (𝔻\{b}) a b g)(H:LandedPath (𝔻\{b}) a b h):
    Lnd Pᶜ (φ∘g) (φ∘h):=by
  let U:=ball (-b) 1
  let g':ℝ→ℂ:=fun t=>g t-b
  let h':ℝ→ℂ:=fun t=>h t-b
  have hU0:(0:ℂ)∈U:=by simpa[U,mem_ball,dist_eq_norm] using hb
  have hTrans:∀z:ℂ,z∈𝔻→z-b∈U:=by
    intro z hz
    simpa[U,mem_ball,dist_eq_norm,sub_neg_eq_add] using hz
  have hBack:∀z∈U,z+b∈𝔻:=by
    intro z hz
    simpa[U,mem_ball,dist_eq_norm,sub_neg_eq_add] using hz
  have hLift {q:ℝ→ℂ}(Q:LandedPath (𝔻\{b}) a b q):
      LandedPath (U\{0}) (a-b) 0 (fun t=>q t-b):=by
    refine ⟨Q.1.sub continuousOn_const,?_,by simp[Q.2.2.1],by simp[Q.2.2.2]⟩
    intro t ht
    have he:=Q.2.1 ht
    exact ⟨hTrans (q t) he.1,fun hbad=>he.2 (mem_singleton_iff.2 (sub_eq_zero.1 (mem_singleton_iff.1 hbad)))⟩
  have C:=actual_sole_puncture_convex_class (convex_ball (-b) 1) hU0 (hLift G) (hLift H)
  let ψ:=fun z:ℂ=>φ (z+b)
  have hψ:ContinuousOn ψ U:=hφ.comp (by fun_prop) hBack
  have hMap:MapsTo ψ (U\{0}) Pᶜ:=by
    intro z hz hp
    have he:=hNo _ (hBack z hz.1) hp
    exact hz.2 (mem_singleton_iff.2 (by linear_combination he))
  have D:=C.compOn hψ sdiff_subset (by simpa[G.2.2.2] using hU0) hMap
  exact D.congr (fun t ht=>by simp[ψ,g']) (fun t ht=>by simp[ψ,h'])

/-- A parent normalized (not universal-cover) disk path has
a genuine endpoint inside the selected child hole. This is
the correct disk for finite-prefix stabilization. -/
theorem actual_rank_bridge_parent_normalized_lift
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B m H C:ℝ}
    {T:Tower hd c b B}(hc:c∈RepellingInfinite d){n:ℕ}{i:Fin (T.p n)}
    (W:B8PhaseData T n i m H C)
    {s:ℝ}(Caps:RelativePhysicalCapFamily (c:=c) hd W.A W.D W.p s d)
    (hFirst:Caps.u ⟨0,by omega⟩=0)(k:Fin d)(j:Fin (T.q n))
    {ζ:ℝ→ℂ}{γ:ℝ→ℂ}{x:ℂ}(hx:x∈T.K (n+1) (T.child n i j))
    (hζC:ContinuousOn ζ (Ioo (0:ℝ) 1))(hζM:MapsTo ζ (Ioo (0:ℝ) 1) 𝔻)
    (hζ0:Tendsto ζ (𝓝[>]0) (𝓝 (Caps.u k)))
    (hLow:∀ε>0,∀ᶠ t in 𝓝[<] (1:ℝ),((W.g j).T (ζ t)).im<ε)
    (hγ:∀t∈Ioo (0:ℝ) 1,W.Φ (ζ t)=γ t)
    (hγ0:γ 0=W.Φ (Caps.u k))(hγ1:γ 1=x)
    (hγLand:Tendsto γ (𝓝[<]1) (𝓝 x)):
    let r:=capChain 0 (rawCapPath Caps) k.val
    let β:=join (W.Φ∘r) γ
    ∃η:ℝ→ℂ,FullPath 𝔻 (W.p 0) (W.D.ψ (W.A.H x)) η∧EqOn (W.σ∘η) β I₁:=by
  intro r β
  let y:=W.D.ψ (W.A.H x)
  let R:=W.p
  have hR:MapsTo R 𝔻 𝔻:=W.cover.maps.mono_right sdiff_subset
  have hy:y∈𝔻:=W.D.ψb.mapsTo (W.A.CD (W.A.HC ▸ mem_image_of_mem _ (T.child_subset hc n i j hx)))
  have hyPhys:W.σ y=x:=by
    have hxK:=T.child_subset hc n i j hx
    have hH:W.A.H x∈W.A.C:=W.A.HC ▸ mem_image_of_mem _ hxK
    change W.A.Q (W.D.φ (W.D.ψ (W.A.H x)))=x
    rw[W.D.left _ (W.A.CD hH)]
    exact W.A.QH (W.A.KV hxK)
  have hζ:∀ᶠ t in 𝓝[<] (1:ℝ),ζ t∈𝔻:=(eventually_mem_set.mpr (Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1))).mono fun _ ht=>hζM ht
  have hL:Tendsto (W.Φ∘ζ) (𝓝[<]1) (𝓝 x):=hγLand.congr'
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1))).mono fun _ ht=>(hγ _ ht).symm)
  have hP1:=actual_B8_normalized_child_approach_point hc W j hx hζ hLow hL
  have hP0:Tendsto (R∘ζ) (𝓝[>]0) (𝓝 (R (Caps.u k))):=
    ((W.cover.diff.differentiableAt (isOpen_ball.mem_nhds (Caps.uMem k))).continuousAt.tendsto.comp hζ0)
  let v:=TauCeti.extendIoo (0:ℝ) 1 (R (Caps.u k)) y (R∘ζ)
  have hvC:ContinuousOn v I₁:=TauCeti.continuousOn_Icc_extendIoo
    (W.cover.diff.continuousOn.comp hζC hζM) hP0 hP1
  have hv0:v 0=R (Caps.u k):=TauCeti.extendIoo_apply_of_le_left le_rfl
  have hv1:v 1=y:=TauCeti.extendIoo_apply_of_left_lt_of_right_le one_pos le_rfl
  have hvEq:EqOn v (R∘ζ) (Ioo (0:ℝ) 1):=fun _ ht=>TauCeti.extendIoo_apply_of_mem_Ioo ht
  have hvM:MapsTo v I₁ 𝔻:=by
    intro t ht
    rcases ht.1.eq_or_lt with e|ht0
    · have e':t=0:=e.symm
      rw[e',hv0];exact hR (Caps.uMem k)
    rcases ht.2.eq_or_lt with e|ht1
    · rw[e,hv1];exact hy
    · rw[hvEq ⟨ht0,ht1⟩];exact hR (hζM ⟨ht0,ht1⟩)
  have hTail:EqOn (W.σ∘v) γ I₁:=by
    intro t ht
    rcases ht.1.eq_or_lt with e|ht0
    · have e':t=0:=e.symm
      rw[e',Function.comp_apply,hv0,hγ0];rfl
    rcases ht.2.eq_or_lt with e|ht1
    · rw[e,Function.comp_apply,hv1,hyPhys,hγ1]
    · rw[Function.comp_apply,hvEq ⟨ht0,ht1⟩,Function.comp_apply]
      exact hγ _ ⟨ht0,ht1⟩
  have hPrefix:FullPath 𝔻 0 (Caps.u k) r:=by
    have h0:rawCapVertex Caps 0=0:=by simp[rawCapVertex,show 0<d by omega,hFirst]
    have hk:rawCapVertex Caps k.val=Caps.u k:=by simp[rawCapVertex,k.isLt]
    have h:=actual_cap_chain_full_path (rawCapVertex Caps) (rawCapPath Caps)
      (actual_rawCapVertex_mem Caps 0) (fun l hl=>actual_raw_cap_ordered_edge Caps (hl.trans k.isLt))
    simpa[r,h0,hk] using h
  have hPrefix':FullPath 𝔻 (R 0) (R (Caps.u k)) (R∘r):=
    ⟨W.cover.diff.continuousOn.comp hPrefix.1 hPrefix.2.1,hR.comp hPrefix.2.1,
      congrArg R hPrefix.2.2.1,congrArg R hPrefix.2.2.2⟩
  refine ⟨join (R∘r) v,hPrefix'.cat ⟨hvC,hvM,hv0,hv1⟩,?_⟩
  intro t ht
  dsimp[β,ActualB13LandedPathClass.join,Function.comp_apply]
  split_ifs with e
  · rfl
  · exact hTail ⟨by linarith,by linarith[ht.2]⟩

/-- Compare the old fixed physical terminal tail with the
literal ordered bridge followed by the actual immediately
refined terminal tail, at any finite horizon no larger than
the old period. Both normalized paths are in one filled disk;
only the unique own prefix mark can occur there. -/
theorem actual_one_step_fixed_terminal_prefix_stabilization
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}(V:RetainedB8Tower T hc Hphys m H C)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)){M:ℕ}(hM:M≤T.p n)
    {a a':ℂ}{g h β η:ℝ→ℂ}
    (G:LandedPath (phaseHost T n i\{criticalOrbit d c (i.val+1)}) a (criticalOrbit d c (i.val+1)) g)
    (H:LandedPath (phaseHost T (n+1) (T.child n i j)\{criticalOrbit d c (i.val+1)})
      a' (criticalOrbit d c (i.val+1)) h)
    (ha:a∈T.K n i)(ha':a'∈T.K (n+1) (T.child n i j))
    (hη:FullPath 𝔻 ((V.W n i).D.ψ ((V.W n i).A.H a))
      ((V.W n i).D.ψ ((V.W n i).A.H a')) η)
    (hβ:EqOn ((V.W n i).σ∘η) β I₁)
    (hSafe:∀t∈I₁,β t≠criticalOrbit d c (i.val+1)):
    Lnd (finitePostcritical d c M)ᶜ g (join β h):=by
  let W:=V.W n i
  let w:=criticalOrbit d c (i.val+1)
  let v:=W.D.ψ (W.A.H w)
  obtain ⟨D⟩:=actual_phase_petal_host_data V n i
  have hOldW:w∈T.K n i:=actual_tower_prefix_point_mem_own_flower T n i
  have hOld:w∈phaseHost T n i:=D.hostPetals hOldW
  have hNewSub:phaseHost T (n+1) (T.child n i j)⊆phaseHost T n i:=
    actual_refined_terminal_cell_subset T hc n i j
  have hHC:ContinuousOn D.g (phaseHost T n i):=D.gd.continuousOn
  obtain ⟨hv,hvP,hNo⟩:=actual_filled_disk_prefix_unique hc n i W hM
  have hDgW:D.g (criticalOrbit d c (i.val+1))=v:=D.cap _ hOldW
  have hGm:MapsTo g I₁ (phaseHost T n i):=by
    intro t ht
    by_cases e:t=1
    · rw[e,G.2.2.2];exact hOld
    · exact (G.2.1 ⟨ht.1,lt_of_le_of_ne ht.2 e⟩).1
  have hHm:MapsTo h I₁ (phaseHost T n i):=by
    intro t ht
    by_cases e:t=1
    · rw[e,H.2.2.2];exact hOld
    · exact hNewSub (H.2.1 ⟨ht.1,lt_of_le_of_ne ht.2 e⟩).1
  have hLG:LandedPath (𝔻\{v}) (D.g a) v (D.g∘g):=by
    refine ⟨hHC.comp G.1 hGm,?_,by simp[G.2.2.1],by simp[G.2.2.2,hDgW]⟩
    intro t ht
    have hz:=G.2.1 ht
    refine ⟨D.gm hz.1,?_⟩
    intro e
    have h':D.g (g t)=D.g w:=(mem_singleton_iff.1 e).trans hDgW.symm
    exact hz.2 (mem_singleton_iff.2 (D.gi hz.1 hOld h'))
  have hLH:LandedPath (𝔻\{v}) (D.g a') v (D.g∘h):=by
    refine ⟨hHC.comp H.1 hHm,?_,by simp[H.2.2.1],by simp[H.2.2.2,hDgW]⟩
    intro t ht
    have hz:=H.2.1 ht
    refine ⟨D.gm (hNewSub hz.1),?_⟩
    intro e
    have h':D.g (h t)=D.g w:=(mem_singleton_iff.1 e).trans hDgW.symm
    exact hz.2 (mem_singleton_iff.2 (D.gi (hNewSub hz.1) hOld h'))
  have hη':FullPath (𝔻\{v}) (D.g a) (D.g a') η:=by
    refine ⟨hη.1,?_,hη.2.2.1.trans (D.cap _ ha).symm,
      hη.2.2.2.trans (D.cap _ (T.child_subset hc n i j ha')).symm⟩
    intro t ht
    refine ⟨hη.2.1 ht,?_⟩
    intro e
    have he:=hβ ht
    change W.σ (η t)=β t at he
    rw[mem_singleton_iff.1 e,hvP] at he
    exact hSafe t ht he.symm
  have hJ:LandedPath (𝔻\{v}) (D.g a) v (join η (D.g∘h)):=by
    refine ⟨join_continuous hη'.1 hLH.1 (hη'.2.2.2.trans hLH.2.2.1.symm),?_,
      (join_zero _ _).trans hη'.2.2.1,(join_one _ _).trans hLH.2.2.2⟩
    intro t ht
    dsimp[ActualB13LandedPathClass.join];split_ifs with e
    · exact hη'.2.1 ⟨by linarith[ht.1],by linarith⟩
    · exact hLH.2.1 ⟨by linarith,by linarith[ht.2]⟩
  have hσ:ContinuousOn W.σ 𝔻:=W.A.Qdiff.continuousOn.comp W.D.φd.continuousOn W.D.φb.mapsTo
  have hC:=actual_filled_disk_one_prefix_landed_class hσ (D.gm (D.hostPetals ha)) hv hNo hLG hJ
  refine hC.congr (fun t ht=>D.physical _ (hGm ht)) ?_
  intro t ht
  change W.σ (join η (D.g∘h) t)=join β h t
  dsimp[ActualB13LandedPathClass.join];split_ifs with e
  · exact hβ ⟨by linarith[ht.1],by linarith⟩
  · exact D.physical _ (hHm ⟨by linarith,by linarith[ht.2]⟩)

end GeneralMultibrot.ActualNormalizedFilledEnd
