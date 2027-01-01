/- Exact finite punctured-plane end correspondence from genuine
homeomorphisms whose two directions preserve bounded sets. The
conclusion is an actual marked end, not a chosen prime-end access.
The proof excludes wandering among different punctures by genuine
connected punctured disks. Reconstructed draft, fresh kernel check pending. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedCollapse
public import GeneralMultibrot.ActualPrimitiveCoherentRootStep
public import GeneralMultibrot.ActualPrimitiveFiniteConfigurationMotion
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Connected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open Function hiding extend
open scoped Classical
open GeneralMultibrot.ActualPrimitiveMarkedCollapse GeneralMultibrot.ActualPrimitiveCoherentRootStep
open GeneralMultibrot.ActualPrimitiveFiniteConfigurationMotion
namespace GeneralMultibrot.ActualPrimitivePuncturedPlaneEnds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3400000

def BoundedOn (f:ℂ→ℂ)(X:Set ℂ):Prop:=
  ∀R:ℝ,∃S:ℝ,∀z∈X,‖z‖≤R→‖f z‖≤S

theorem actual_finite_separation {n:ℕ}(x:Fin n→ℂ)(hx:Injective x):
    ∃r:ℝ,0<r∧Pairwise (fun i j=>Disjoint (ball (x i) r) (ball (x j) r)):=by
  let a:Fin n × Fin n→ℝ:=fun q=>if q.1=q.2 then 1 else dist (x q.1) (x q.2)
  have ha(q:Fin n × Fin n):0<a q:=by
    by_cases he:q.1=q.2
    · simp[a,he]
    · simp[a,he,dist_pos.2 (hx.ne he)]
  obtain ⟨δ,hδ,hmin⟩:=actual_finite_positive_min a ha
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro i j hne
  apply disjoint_left.2
  intro z hz hz'
  have hD:δ≤dist (x i) (x j):=by simpa[a,hne] using hmin (i,j)
  have h:=dist_triangle (x i) z (x j)
  have h1:=Metric.mem_ball.1 hz
  have h2:=Metric.mem_ball.1 hz'
  rw[dist_comm z (x i)] at h1
  linarith

theorem punctured_positive_ball {x:ℂ}{r:ℝ}(hr:0<r):
    (ball x r\{x}).Nonempty:=by
  let w:=x+((r/2:ℝ):ℂ)
  have hw:dist w x=r/2:=by
    rw[dist_eq_norm,show w-x=((r/2:ℝ):ℂ) by dsimp[w];ring,
      norm_real,Real.norm_of_nonneg (half_pos hr).le]
  exact ⟨w,mem_ball.2 (by rw[hw];linarith),fun he=>by
    have h:dist w x=0:=dist_eq_zero.2 (mem_singleton_iff.1 he)
    linarith⟩

variable {n m:ℕ}{x:Fin n→ℂ}{y:Fin m→ℂ}
variable (hx:Injective x)(hy:Injective y)
variable (H:↥((range x)ᶜ) ≃ₜ ↥((range y)ᶜ))
variable (hBound:BoundedOn (extend H) (range x)ᶜ)

include hx hBound in
/-- Over a small genuine punctured source disk the image lies in one
of a finite family of pairwise disjoint target disks of any radius. -/
theorem actual_puncture_one_ball (i:Fin n){r:ℝ}(hr:0<r)
    (hDis:Pairwise (fun j k=>Disjoint (ball (y j) r) (ball (y k) r))):
    ∃j:Fin m,∃δ>0,ball (x i) δ\{x i}⊆(range x)ᶜ∧
      MapsTo (extend H) (ball (x i) δ\{x i}) (ball (y j) r):=by
  obtain ⟨s,hs,hS⟩:=actual_finite_separation x hx
  have hX:ball (x i) s\{x i}⊆(range x)ᶜ:=by
    rintro z hz ⟨k,hk⟩
    by_cases he:k=i
    · exact hz.2 (he▸hk.symm)
    · exact disjoint_left.1 (hS he) (hk▸mem_ball_self hs) hz.1
  obtain ⟨M,hM⟩:=hBound (‖x i‖+1)
  let C:Set ℂ:=closedBall 0 M\(⋃j,ball (y j) r)
  have hC:IsCompact C:=(isCompact_closedBall _ _).diff (isOpen_iUnion fun _=>isOpen_ball)
  have hCY:C⊆(range y)ᶜ:=by
    rintro z hz ⟨j,rfl⟩
    exact hz.2 (mem_iUnion.2 ⟨j,mem_ball_self hr⟩)
  let B:Set ↥((range y)ᶜ):=Subtype.val⁻¹'C
  have hB:IsCompact B:=by
    apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).2
    rw[show Subtype.val ''B=C by
      ext z;constructor
      · rintro ⟨w,hw,rfl⟩;exact hw
      · intro hz;exact ⟨⟨z,hCY hz⟩,hz,rfl⟩]
    exact hC
  let A:Set ℂ:=(fun z:↥((range y)ᶜ)=>(H.symm z:ℂ)) ''B
  have hA:IsCompact A:=hB.image (continuous_subtype_val.comp H.symm.continuous)
  have hiA:x i∉A:=by
    rintro ⟨z,hz,he⟩
    exact (H.symm z).2 ⟨i,he.symm⟩
  obtain ⟨ρ,hρ,hρA⟩:=Metric.mem_nhds_iff.1 (hA.isClosed.isOpen_compl.mem_nhds hiA)
  let δ:=min s (min 1 ρ)
  have hδ:0<δ:=lt_min hs (lt_min one_pos hρ)
  let U:=ball (x i) δ\{x i}
  have hUS:U⊆ball (x i) s\{x i}:=sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))
  have hUX:U⊆(range x)ᶜ:=hUS.trans hX
  have hF:ContinuousOn (extend H) U:=(extend_cont H).mono hUX
  have hMap:MapsTo (extend H) U (⋃j,ball (y j) r):=by
    intro z hz
    by_contra he
    have hzX:=hUX hz
    have hzN:‖z‖≤‖x i‖+1:=by
      have hh:=norm_add_le (z-x i) (x i)
      rw[sub_add_cancel,←dist_eq_norm] at hh
      have hd:=mem_ball.1 hz.1
      have hδ1:δ≤1:=(min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hzC:extend H z∈C:=⟨mem_closedBall_zero_iff.2 (hM z hzX hzN),he⟩
    have hzA:z∈A:=by
      refine ⟨H ⟨z,hzX⟩,?_,?_⟩
      · change (H ⟨z,hzX⟩:ℂ)∈C
        rwa[←extend_at H hzX]
      · exact congrArg Subtype.val (H.symm_apply_apply ⟨z,hzX⟩)
    exact hρA (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz.1) hzA
  have hUC:IsConnected U:=TauCeti.isConnected_ball_sdiff_singleton
    (by rw[Complex.rank_real_complex];norm_num) _ hδ
  have hIm:IsConnected (extend H ''U):=hUC.image _ hF
  obtain ⟨w,hw⟩:=hIm.nonempty
  have hwU:w∈⋃j,ball (y j) r:=by
    obtain ⟨z,hz,rfl⟩:=hw
    exact hMap hz
  obtain ⟨j,hj⟩:=mem_iUnion.1 hwU
  let V:=⋃k:{k:Fin m//k≠j},ball (y k.val) r
  have hV:IsOpen V:=isOpen_iUnion fun _=>isOpen_ball
  have hDisj:Disjoint (ball (y j) r) V:=by
    apply disjoint_left.2
    intro z hz h
    obtain ⟨k,hk⟩:=mem_iUnion.1 h
    exact disjoint_left.1 (hDis k.property) hk hz
  have hSub:extend H ''U⊆ball (y j) r∪V:=by
    rintro z ⟨u,hu,rfl⟩
    obtain ⟨k,hk⟩:=mem_iUnion.1 (hMap hu)
    by_cases he:k=j
    · exact Or.inl (he▸hk)
    · exact Or.inr (mem_iUnion.2 ⟨⟨k,he⟩,hk⟩)
  rcases hIm.isPreconnected.subset_or_subset isOpen_ball hV hDisj hSub with hL|hR
  · exact ⟨j,δ,hδ,hUX,fun z hz=>hL (mem_image_of_mem _ hz)⟩
  · exact False.elim (disjoint_left.1 hDisj hj (hR hw))

include hx hy hBound in
theorem actual_puncture_end (i:Fin n):
    ∃j:Fin m,EndTo {x i} {y j} (extend H):=by
  obtain ⟨r,hr,hDis⟩:=actual_finite_separation y hy
  obtain ⟨j,δ,hδ,hX,hMap⟩:=actual_puncture_one_ball hx H hBound i hr hDis
  refine ⟨j,?_⟩
  intro O hO hYO
  obtain ⟨t,ht,hO'⟩:=Metric.mem_nhds_iff.1 (hO.mem_nhds (hYO (mem_singleton _)))
  let s:=min r t
  have hs:0<s:=lt_min hr ht
  have hDS:Pairwise (fun k l=>Disjoint (ball (y k) s) (ball (y l) s)):=fun k l h=>
    (hDis h).mono (ball_subset_ball (min_le_left _ _)) (ball_subset_ball (min_le_left _ _))
  obtain ⟨k,δ',hδ',hX',hMap'⟩:=actual_puncture_one_ball hx H hBound i hs hDS
  have he:k=j:=by
    obtain ⟨z,hz⟩:=punctured_positive_ball (x:=x i) (lt_min hδ hδ')
    have h1:=hMap ⟨ball_subset_ball (min_le_left _ _) hz.1,hz.2⟩
    have h2:=ball_subset_ball (min_le_left _ _) (hMap' ⟨ball_subset_ball (min_le_right _ _) hz.1,hz.2⟩)
    by_contra hn
    exact disjoint_left.1 (hDis hn) h2 h1
  subst k
  exact ⟨ball (x i) δ',isOpen_ball,singleton_subset_iff.2 (mem_ball_self hδ'),
    fun z hz=>hO' (ball_subset_ball (min_le_right _ _) (hMap' hz))⟩

end GeneralMultibrot.ActualPrimitivePuncturedPlaneEnds
