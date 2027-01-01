/- SPDX-License-Identifier: Apache-2.0
Actual complete canonical finite-edge uniformity and exact actual inverse disk refinement. -/
module
public import GeneralMultibrot.CanonicalMeasuredFamily
public import GeneralMultibrot.CanonicalBoundaryQUFull
public import GeneralMultibrot.ActualPrimitiveStripRelativeHeight
public import GeneralMultibrot.ActualPrimitiveUniformEndChain
@[expose] public section
/- Exact original draft and SHA provenance archived: ActualPrimitiveFullCanonicalLeaves.lean -/
section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalQuadIntegral
namespace GeneralMultibrot.ActualPrimitiveFullCanonicalLeaves
set_option maxHeartbeats 4000000
variable {ι:Type}{Y:Set ℂ}{N:ι→ Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
theorem actual_family_for_rec (H : Sys Y N P h) {m : ℕ}
    (a : Fin m → Arc P h) (hneq : ∀ i j, i ≠ j → ¬ (a i).Rel H.pos (a j))
    (R : ∀ i, Rec (a i)) :
    ∃ D:MeasuredCanonicalFamily H a,D.R=R := by
  classical
  let X : Fin m → ℝ := fun i => max 0 ((R i).W - 2)
  let q : Fin m → ℂ → ℂ := fun i z => P (a i).e ((R i).Φ (z+1))
  have hbox (i : Fin m) (z : ℂ) (hz : z ∈ Bx (X i)) :
      (z+1 : ℂ) ∈ Bx (R i).W ∧ (z+1).re ∈ Ioo 1 ((R i).W-1) := by
    have hp : 0 < (R i).W - 2 := by
      by_contra hp
      have h0 : X i = 0 := max_eq_left (not_lt.mp hp)
      exact (not_lt.mpr hz.1.1.le) (h0 ▸ hz.1.2)
    have he : X i = (R i).W-2 := max_eq_right hp.le
    have hz₀ := hz.1.1
    have hz₁ := hz.1.2
    rw [he] at hz₁
    refine ⟨⟨⟨?_,?_⟩,?_⟩,⟨?_,?_⟩⟩
    · simp; linarith
    · simp; linarith
    · simpa using hz.2
    · simp; linarith
    · simp; linarith
  have rect : Rects Y X q := by
    refine ⟨fun i => le_max_left _ _,?_,?_,?_,?_⟩
    · intro i
      exact (H.af (a i).e).diff.comp ((R i).q.d.comp (by fun_prop)
        (fun z hz => (hbox i z hz).1)) (fun z hz => (R i).q.m (hbox i z hz).1)
    · intro i z hz z' hz' e
      have he := meet_self H (R i) (hbox i z hz).1 (hbox i z' hz').1
        (hbox i z hz).2 (hbox i z' hz').2 e
      exact add_right_cancel he
    · intro i z hz
      exact (H.af (a i).e).maps ((R i).q.m (hbox i z hz).1)
    · intro i j hij
      refine disjoint_left.mpr ?_
      rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
      exact hneq i j hij (meet_rel H (R i) (R j) (hbox i z hz).1 (hbox j w hw).1
        (hbox i z hz).2 (hbox j w hw).2 he.symm)
  have hwin (i : Fin m) (x : ℝ) (hx : x ∈ Ioo 0 (X i)) :
      x+1 ∈ Ioo 0 (R i).W := by
    have hp : 0 < (R i).W-2 := by
      by_contra hn
      have h0 : X i = 0 := max_eq_left (not_lt.mp hn)
      exact (not_lt.mpr hx.1.le) (h0 ▸ hx.2)
    have he : X i = (R i).W-2 := max_eq_right hp.le
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have eqLeaf (i : Fin m) (x y : ℝ) :
      q i (x+y*I) = P (a i).e ((R i).Φ ((x+1:ℝ)+y*I)) := by
    change P (a i).e ((R i).Φ ((x:ℂ)+y*I+1)) = _
    congr 2
    push_cast
    ring
  refine ⟨⟨R,X,q,fun _ => rfl,fun _ _ => rfl,rect,?_,?_⟩,rfl⟩
  · intro i x hx O hO
    obtain ⟨ε,hε,hlow⟩ := (H.af (a i).e).low O hO
    obtain ⟨v,hv⟩ := (R i).q.start (x+1) (hwin i x hx)
    have hv' : Tendsto (fun y : ℝ => ((R i).Φ ((x+1:ℝ)+y*I)).im) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have := (continuous_im.tendsto (v:ℂ)).comp hv
      simpa [Function.comp_def] using this
    filter_upwards [(pt_ev (hwin i x hx)).1,hv'.eventually_lt_const hε] with y hy hlow'
    rw [eqLeaf]
    exact hlow _ ((R i).q.m hy) hlow'
  · intro i x hx O hO
    obtain ⟨ε,hε,hlow⟩ := (H.af (a i).f).low O hO
    obtain ⟨v,hv,hlim⟩ := (R i).q.fin (x+1) (hwin i x hx)
    have hvJ : v ∈ (a i).J := by rw [(R i).J_eq]; exact hv
    obtain ⟨α,β,γ,δ,C⟩ := H.cf (a i).L (a i).N
    obtain ⟨u,hu⟩ := C.lim_up (a i).L.m hvJ
    have hS : Tendsto (fun y : ℝ => (R i).Φ ((x+1:ℝ)+y*I)) (𝓝[<] (1:ℝ))
        (𝓝[S (h (a i).e)] ((v:ℂ)+h (a i).e*I)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim,((pt_ev (hwin i x hx)).2).mono fun y hy => (R i).q.m hy⟩
    have ht : Tendsto (fun y : ℝ => ((a i).T ((R i).Φ ((x+1:ℝ)+y*I))).im)
        (𝓝[<] (1:ℝ)) (𝓝 0) := by
      have := (continuous_im.tendsto (u:ℂ)).comp (hu.comp hS)
      simpa [Function.comp_def] using this
    filter_upwards [(pt_ev (hwin i x hx)).2,ht.eventually_lt_const hε] with y hy hlow'
    rw [eqLeaf,← (a i).L.c _ ((R i).q.m hy)]
    exact hlow _ ((a i).L.m ((R i).q.m hy)) hlow'


/-- A complete marked rectangle with both horizontal finite-edge
limits, rather than only pointwise vertical ray limits. -/
def FullEdge {a:Arc P h}(R:Rec a):Prop:=
  (∀x∈Ioo 0 R.W,∃u:ℝ,Tendsto R.Φ (𝓝[Bx R.W] (x:ℂ)) (𝓝 (u:ℂ)))∧
  ∀x∈Ioo 0 R.W,∃u∈a.J,Tendsto R.Φ (𝓝[Bx R.W] ((x:ℂ)+I)) (𝓝 ((u:ℂ)+h a.e*I))

theorem actual_full_edge_rec (H:Sys Y N P h)(a:Arc P h):∃R:Rec a,FullEdge R:=by
  obtain ⟨lo,hi,hlo,hJ⟩:=H.Jv_Ioo a.L a.N
  obtain ⟨W,Φ,Ψ,p,q,Q⟩:=boundary_quadMap_full (h a.e) lo hi (H.pos _) hlo
  let R:Rec a:=⟨lo,hi,W,Φ,Ψ,hlo,hJ,Q.base.quad⟩
  refine ⟨R,Q.lowForward,?_⟩
  intro x hx
  obtain ⟨u,hu,hU⟩:=Q.highForward x hx
  refine ⟨u,?_,hU⟩
  change u∈Jv (h a.e) (h a.f) a.T
  rw [hJ]
  exact hu

/-- The entire finite measured family may be chosen with these
true full-edge limits, and EXACTLY the same weights as any other
canonical measured family of the identical arc enumeration. -/
theorem actual_full_edge_family (H:Sys Y N P h){m:ℕ}(a:Fin m→ Arc P h)
    (hneq:∀i j,i≠j→¬(a i).Rel H.pos (a j)):
    ∃D:MeasuredCanonicalFamily H a,(∀i,FullEdge (D.R i))∧
      ∀D':MeasuredCanonicalFamily H a,D'.X=D.X:=by
  choose R hR using fun i=>actual_full_edge_rec H (a i)
  obtain ⟨D,hD⟩:=actual_family_for_rec H a hneq R
  refine ⟨D,fun i=>hD.symm ▸ hR i,?_⟩
  intro D'
  funext i
  rw [D.width_eq,D'.width_eq,←(D.R i).wid,←(D'.R i).wid]

/-- Compact finite horizontal edge neighborhood uniformity in a
rectangle of arbitrary width. This is the precise relative version
of the verified strip tube argument. -/
lemma actual_relative_tube {B:Set ℂ}{y₀:ℝ}{s:Set ℝ}(hs:IsCompact s){Q:ℂ→ Prop}
    (H:∀x∈s,∀ᶠz in 𝓝[B] ((x:ℂ)+y₀*I),Q z):
    ∃r>0,∀z∈B,z.re∈s→|z.im-y₀|<r→ Q z:=by
  refine hs.induction_on (p:=fun s=>∃r>0,∀z∈B,z.re∈s→|z.im-y₀|<r→ Q z) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨r,hr,h1⟩;exact ⟨r,hr,fun z hz h2 h3=>h1 z hz (hst h2) h3⟩
  · rintro s t ⟨r,hr,h1⟩ ⟨r',hr',h2⟩
    refine ⟨min r r',lt_min hr hr',fun z hz h3 h4=>?_⟩
    rcases h3 with h3|h3
    · exact h1 z hz h3 (h4.trans_le (min_le_left _ _))
    · exact h2 z hz h3 (h4.trans_le (min_le_right _ _))
  · intro x hx
    obtain ⟨ε,hε,h1⟩:=Metric.mem_nhdsWithin_iff.1 (H x hx)
    refine ⟨Metric.ball x (ε/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)),ε/2,by positivity,fun z hz h2 h3=>h1 ⟨?_,hz⟩⟩
    rw [mem_ball,dist_eq_norm]
    rw [mem_ball,Real.dist_eq] at h2
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1:(z-((x:ℂ)+y₀*I)).re=z.re-x:=by simp
    have e2:(z-((x:ℂ)+y₀*I)).im=z.im-y₀:=by simp
    rw [e1,e2];linarith

/-- True uniform initial and final physical neighborhood approach
for all leaves of the width-one central rectangle, including the
closed transverse range endpoints. This is what permits a common
later physical thin contour choice. -/
theorem actual_full_edge_uniform (H:Sys Y N P h){m:ℕ}{a:Fin m→ Arc P h}
    (D:MeasuredCanonicalFamily H a)(k:Fin m)(hFull:FullEdge (D.R k))(hX:0<D.X k)
    (O₀ O₁:Set ℂ)(hO₀:O₀∈N (a k).e)(hO₁:O₁∈N (a k).f):
    ∃δ:ℝ,0<δ∧δ≤1/4∧
      (∀x∈Icc (0:ℝ) (D.X k),∀y∈Ioo (0:ℝ) δ,D.q k ((x:ℂ)+(y:ℂ)*I)∈O₀)∧
      (∀x∈Icc (0:ℝ) (D.X k),∀y∈Ioo (1-δ) (1:ℝ),D.q k ((x:ℂ)+(y:ℂ)*I)∈O₁):=by
  let R:=D.R k
  have hW:2<R.W:=by have he:=D.width_eq k;rw [he] at hX;by_contra! hh;rw [max_eq_left (by linarith)] at hX;exact lt_irrefl _ hX
  have hEq:D.X k=R.W-2:=(D.width_eq k).trans (max_eq_right (by linarith))
  let S₀:=Icc (1:ℝ) (R.W-1)
  have hSC:S₀⊆Ioo 0 R.W:=fun z hz=>⟨by linarith [hz.1],by linarith [hz.2]⟩
  obtain ⟨ε₀,hε₀,hLow₀⟩:=(H.af (a k).e).low O₀ hO₀
  obtain ⟨ε₁,hε₁,hLow₁⟩:=(H.af (a k).f).low O₁ hO₁
  have hL(x:ℝ)(hx:x∈S₀):∀ᶠz in 𝓝[Bx R.W] ((x:ℂ)+(0:ℝ)*I),(R.Φ z).im<ε₀:=by
    obtain ⟨u,hu⟩:=hFull.1 x (hSC hx)
    have hLim:=((continuous_im.tendsto (u:ℂ)).comp hu)
    simpa only [ofReal_zero,zero_mul,add_zero,ofReal_im,Function.comp_def] using hLim.eventually_lt_const hε₀
  have hH(x:ℝ)(hx:x∈S₀):∀ᶠz in 𝓝[Bx R.W] ((x:ℂ)+(1:ℝ)*I),((a k).T (R.Φ z)).im<ε₁:=by
    obtain ⟨u,hu,hU⟩:=hFull.2 x (hSC hx)
    obtain ⟨v,hV⟩:=(a k).up H hu
    have hU':Tendsto R.Φ (𝓝[Bx R.W] ((x:ℂ)+I)) (𝓝[S (h (a k).e)] ((u:ℂ)+h (a k).e*I)):=
      tendsto_nhdsWithin_iff.mpr ⟨hU,eventually_mem_nhdsWithin.mono fun z hz=>R.q.m hz⟩
    have hLim:=(continuous_im.tendsto (v:ℂ)).comp ((hV.mono_right nhdsWithin_le_nhds).comp hU')
    simpa only [ofReal_one,one_mul,ofReal_im,Function.comp_def] using hLim.eventually_lt_const hε₁
  obtain ⟨r,hr,hR⟩:=actual_relative_tube (B:=Bx R.W) (y₀:=0) (s:=S₀) isCompact_Icc hL
  obtain ⟨s,hs,hS⟩:=actual_relative_tube (B:=Bx R.W) (y₀:=1) (s:=S₀) isCompact_Icc hH
  let δ:=min (min r s) (1/4)
  have hδ:0<δ:=lt_min (lt_min hr hs) (by norm_num)
  have hδ1:δ≤1/4:=min_le_right _ _
  have hPt(x y:ℝ)(hx:x∈Icc (0:ℝ) (D.X k))(hy:y∈Ioo (0:ℝ) 1):
      ((x+1:ℝ):ℂ)+(y:ℂ)*I∈Bx R.W∧((((x+1:ℝ):ℂ)+(y:ℂ)*I):ℂ).re∈S₀:=by
    have hxr:x+1∈S₀:=by rw [hEq] at hx;exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    refine ⟨GeneralMultibrot.CanonicalQuadCore.bx_pt (hSC hxr) hy,?_⟩
    simpa using hxr
  have hChart(x y:ℝ):D.q k ((x:ℂ)+(y:ℂ)*I)=P (a k).e (R.Φ (((x+1:ℝ):ℂ)+(y:ℂ)*I)):=by
    rw [D.chart_eq]
    congr 2
    push_cast
    ring
  refine ⟨δ,hδ,hδ1,?_,?_⟩
  · intro x hx y hy
    have hY:y∈Ioo (0:ℝ) 1:=⟨hy.1,hy.2.trans_le (hδ1.trans (by norm_num))⟩
    let hPt':ℂ:=((x+1:ℝ):ℂ)+(y:ℂ)*I
    obtain ⟨hB,hRe⟩:=hPt x y hx hY
    rw [hChart]
    apply hLow₀ _ (R.q.m hB)
    apply hR _ hB hRe
    have hReIm:hPt'.im=y:=by simp [hPt']
    change |hPt'.im-0|<r
    rw [hReIm,sub_zero,abs_of_pos hy.1]
    exact hy.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · intro x hx y hy
    have hY:y∈Ioo (0:ℝ) 1:=⟨by linarith [hy.1],hy.2⟩
    let z:ℂ:=((x+1:ℝ):ℂ)+(y:ℂ)*I
    obtain ⟨hB,hRe⟩:=hPt x y hx hY
    rw [hChart,←(a k).L.c _ (R.q.m hB)]
    apply hLow₁ _ ((a k).L.m (R.q.m hB))
    apply hS _ hB hRe
    change |z.im-1|<s
    rw [show z.im=y by simp [z],abs_of_neg (sub_neg.2 hy.2)]
    linarith [hy.1,show δ≤s from (min_le_left _ _).trans (min_le_right _ _)]

end GeneralMultibrot.ActualPrimitiveFullCanonicalLeaves

end

/- Exact original draft and SHA provenance archived: ActualPrimitiveRefinedDiskEquivalence.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitiveActualDiskFibers
open GeneralMultibrot.ActualPrimitiveOriginalCoreComponents GeneralMultibrot.ActualPrimitiveUniformCoreCutoff
open GeneralMultibrot.ActualPrimitiveRefinedEndModels GeneralMultibrot.ActualPrimitiveMarkedRefinement
namespace GeneralMultibrot.ActualPrimitiveRefinedDiskEquivalence
set_option maxHeartbeats 3500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:ℕ→Marked d p c}
local notation "n"=>τ*p
local notation "F"=>(criticalIter d c)^[n]

/-- Different actual level components cannot contain the same
physical point, even when they have the same target phase. -/
lemma actual_level_disjoint {T:Marked d p c}{Y Z:T.level n}(h:Y≠Z):Disjoint Y.val Z.val:=by
  apply disjoint_left.2
  intro x hx hz
  obtain ⟨i,y,hy,hY⟩:=Y.property
  obtain ⟨j,z,hz',hZ⟩:=Z.property
  have hx':x∈connectedComponentIn (T.pre n i) y:=hY ▸ hx
  have hz'':x∈connectedComponentIn (T.pre n j) z:=hZ ▸ hz
  have hij:i=j:=by
    by_contra hn
    have hxi:x∈T.pre n i:=connectedComponentIn_subset (T.pre n i) y hx'
    have hxj:x∈T.pre n j:=connectedComponentIn_subset (T.pre n j) z hz''
    exact disjoint_left.1 (T.Bdisj hn) (show F x∈T.B i from hxi) (show F x∈T.B j from hxj)
  subst j
  apply h
  apply Subtype.ext
  rw [hY,hZ]
  exact (connectedComponentIn_eq hx').trans (connectedComponentIn_eq hz'').symm

/-- Every genuine original core gives the same unique corresponding
fine component, independently of its chosen core anchor. -/
theorem actual_refined_disks_equiv (R:RefiningMarks M)(hd:2≤d)(m:ℕ):
    ∃E:(M 0).level n≃(M m).level n,
      (∀Y,(E Y).val⊆Y.val∧ov (E Y)=ov Y∧
        ((M m).actualTower hd).deg d n (E Y)=((M 0).actualTower hd).deg d n Y∧
        ∀x (hx:x∈originalCore Y),refinedDisk R Y x hx m=E Y)∧
      ∀i,E (((M 0).actualTower hd).prim n i)=((M m).actualTower hd).prim n i:=by
  classical
  choose x hx using fun Y:(M 0).level n=>(actual_original_inverse_core R hd Y).2.2.2.1.nonempty
  let e:(M 0).level n→(M m).level n:=fun Y=>refinedDisk R Y (x Y) (hx Y) m
  have hSub:∀i,(M m).B i⊆(M 0).B i:=fun i=>B_antitone R i (Nat.zero_le m)
  have hC(Y:(M 0).level n)(z:ℂ)(hz:z∈originalCore Y):connectedComponentIn ((M 0).pre n (ov Y)) z=Y.val:=by
    obtain ⟨i,w,hw,hY⟩:=Y.property
    have hi:ov Y=i:=(over_iff hd Y i).2 (by rw [hY];exact actual_marked_iterate_component_onto (M 0) hd n i w hw)
    rw [hi,hY]
    exact (connectedComponentIn_eq (show z∈connectedComponentIn ((M 0).pre n i) w from hY ▸ hz.1)).symm
  have hEsub(Y:(M 0).level n):(e Y).val⊆Y.val:=by
    have hh:=actual_refinement_component_intersection hd hSub n (ov Y) (core_mem R m (ov Y) (hx Y).2)
    change connectedComponentIn ((M m).pre n (ov Y)) (x Y)⊆Y.val
    rw [←hh,hC Y (x Y) (hx Y)]
    exact inter_subset_left
  have hX(Y:(M 0).level n):x Y∈(e Y).val:=mem_connectedComponentIn (core_mem R m (ov Y) (hx Y).2)
  have hinj:Injective e:=by
    intro Y Z hEq
    by_contra hn
    exact disjoint_left.1 (actual_level_disjoint (τ:=τ) hn) ((hx Y).1) (hEsub Z (hEq ▸ hX Y))
  have hsurj:Surjective e:=by
    intro W
    obtain ⟨Y,hY,hA⟩:=actual_refined_disk_has_old_core R hd m W
    exact ⟨Y,hA (x Y) (hx Y)⟩
  let E:=Equiv.ofBijective e ⟨hinj,hsurj⟩
  have hAnchor(Y:(M 0).level n):ov (e Y)=ov Y∧∀z (hz:z∈originalCore Y),refinedDisk R Y z hz m=e Y:=by
    obtain ⟨W,hW,hA⟩:=actual_refined_disk_has_old_core R hd m (e Y)
    have he:W=Y:=hinj (hA (x W) (hx W))
    subst W
    exact ⟨hW.symm,hA⟩
  refine ⟨E,fun Y=>⟨hEsub Y,(hAnchor Y).1,actual_refined_end_degree R hd m _ _ (hAnchor Y).1.symm (hAnchor Y).2,(hAnchor Y).2⟩,?_⟩
  intro i
  let Y:=((M 0).actualTower hd).prim n i
  have hn:((n:ℕ):ZMod p)=0:=by push_cast;simp
  let z:ℂ:=(M m).point i
  have hzM:z∈(M 0).K i:=R.cores m i ▸ (M m).point_mem i
  have hz:z∈originalCore Y:=by
    refine ⟨(M 0).core_primary n i hzM,?_⟩
    rw [over_prim hd i]
    have h:= (M 0).core_iter n i hzM
    rw [hn,add_zero] at h
    exact h
  have he:refinedDisk R Y z hz m=e Y:=(hAnchor Y).2 z hz
  change e Y=((M m).actualTower hd).prim n i
  rw [←he]
  apply Subtype.ext
  change connectedComponentIn ((M m).pre n (ov Y)) z=(M m).primary n i
  rw [show ov Y=i from over_prim hd i,Marked.primary,hn,add_zero]

end GeneralMultibrot.ActualPrimitiveRefinedDiskEquivalence

end
