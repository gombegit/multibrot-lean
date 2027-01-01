/- Recovery reconstruction. A genuine outer collar retraction of the
punctured target lifts through the actual sewn regular cover; its
entire compact inner inverse is connected and full. -/
module
public import GeneralMultibrot.ActualALSewnPhysicalDiskFamily
public import GeneralMultibrot.ActualALSewnProperRegionFullness
public import Mathlib.Topology.Homotopy.Lifting
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology unitInterval
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnProperRegionFullness
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily GeneralMultibrot.ActualALProperThinComponents
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnOuterInverse
set_option maxHeartbeats 3500000
variable {d t e:ℕ}{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)

include D in
theorem actual_retracted_regular_inverse_preconnected {V:Set ℂ}
    (T:C(unitInterval×↥(target R),↥(target R)))
    (h0:∀x,T (0,x)=x)(h1:∀x,(T (1,x):ℂ)∈V)
    (hPres:∀s (x:target R),(x:ℂ)∈V→(T (s,x):ℂ)∈V):
    IsPreconnected {z:source R|R.G z.val∈V}∧{z:source R|R.G z.val∈V}.Nonempty:=by
  let X:Set (source R):={z|R.G z.val∈V}
  let F:C(I×↥(source R),↥(target R)):=T.comp ⟨fun q=>(q.1,proj R q.2),continuous_fst.prodMk (D.cover.continuous.comp continuous_snd)⟩
  have hF0:∀x,F (0,x)=proj R x:=fun x=>h0 _
  let L:=D.cover.liftHomotopy F (ContinuousMap.id _) hF0
  have hL0:∀x,L (0,x)=x:=D.cover.liftHomotopy_zero F _ hF0
  have hL:∀s x,proj R (L (s,x))=T (s,proj R x):=
    fun s x=>congrFun (D.cover.liftHomotopy_lifts F _ hF0) (s,x)
  letI:PathConnectedSpace (source R):=isPathConnected_iff_pathConnectedSpace.1 D.sourcePath
  let x₀:source R:=Classical.choice inferInstance
  let z₀:=L (1,x₀)
  have hz₀:z₀∈X:=by change (proj R (L (1,x₀))).val∈V;rw[hL];exact h1 _
  let H:=range (fun x:source R=>L (1,x))
  have hH:IsPreconnected H:=isPreconnected_range (L.continuous.comp (continuous_const.prodMk continuous_id))
  have hHX:H⊆X:=by
    rintro _ ⟨x,rfl⟩
    change (proj R (L (1,x))).val∈V
    rw[hL];exact h1 _
  have hzH:z₀∈H:=mem_range_self x₀
  have hAll:X⊆connectedComponentIn X z₀:=by
    intro x hx
    let A₀:=range (fun s:I=>L (s,x))
    have hA:IsPreconnected A₀:=isPreconnected_range (L.continuous.comp (continuous_id.prodMk continuous_const))
    have hAX:A₀⊆X:=by
      rintro _ ⟨s,rfl⟩
      change (proj R (L (s,x))).val∈V
      rw[hL]
      exact hPres s (proj R x) hx
    have hEnd:L (1,x)∈connectedComponentIn X z₀:=hH.subset_connectedComponentIn hzH hHX (mem_range_self x)
    have hStart:x∈A₀:=⟨0,hL0 x⟩
    have hA0:A₀⊆connectedComponentIn X (L (1,x)):=hA.subset_connectedComponentIn (mem_range_self 1) hAX
    rw[←connectedComponentIn_eq hEnd] at hA0
    exact hA0 hStart
  have he:X=connectedComponentIn X z₀:=hAll.antisymm (connectedComponentIn_subset _ _)
  refine ⟨?_,⟨z₀,hz₀⟩⟩
  change IsPreconnected X
  rw [he]
  exact isPreconnected_connectedComponentIn

include D in
theorem actual_whole_outer_inverse {V:Set ℂ}(hJ:TauCeti.IsJordanDomain V)(hVB:closure V⊆B.D)
    (T:C(unitInterval×↥(target R),↥(target R)))
    (h0:∀x,T (0,x)=x)(h1:∀x,(T (1,x):ℂ)∈V)
    (hPres:∀s (x:target R),(x:ℂ)∈V→(T (s,x):ℂ)∈V)
    (_hd:2≤d)(_hReg:∀z∈A.D,R.G z∈frontier V→deriv R.G z≠0):
    let U:=region A.D V R.G
    IsOpen U∧IsConnected U∧IsCompact (closure U)∧closure U⊆A.D∧
      closure U=region A.D (closure V) R.G∧IsPreconnected (closure U)ᶜ∧
      interior (closure U)=U∧IsSimplyConnected U:=by
  let U:=region A.D V R.G
  let X:Set (source R):={z|R.G z.val∈V}
  obtain ⟨hX,hXn⟩:=actual_retracted_regular_inverse_preconnected D T h0 h1 hPres
  let W:=((↑):source R→ℂ) '' X
  have hW:IsPreconnected W:=hX.image _ continuous_subtype_val.continuousOn
  have hWn:W.Nonempty:=hXn.image _
  have hWU:W⊆U:=by rintro _ ⟨z,hz,rfl⟩;exact ⟨z.property.1,hz⟩
  have hUo:IsOpen U:=actual_region_open A.Dopen hJ.isOpen R.diff.continuousOn
  have hDense:U⊆closure W:=by
    intro z hz
    rw[mem_closure_iff_nhds]
    intro N hN
    obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 (inter_mem hN (hUo.mem_nhds hz))
    have hB: (ball z r).Nontrivial:=(Set.nontrivial_iff_ne_singleton (mem_ball_self hr)).2
      (fun he=>not_isOpen_singleton z (he ▸ isOpen_ball))
    obtain ⟨v,hv,hNo⟩:=((convex_ball z r).isPreconnected.infinite_of_nontrivial hB).exists_notMem_finite D.sourcePunctureFinite
    have hvU: v∈U:=(hR hv).2
    have hvR:v∈source R:=⟨hvU.1,R.maps hvU.1,fun h=>hNo ⟨hvU.1,h⟩⟩
    exact ⟨v,(hR hv).1,⟨⟨v,hvR⟩,hvU.2,rfl⟩⟩
  have hUc:IsConnected U:=⟨hWn.mono hWU,hW.subset_closure hWU hDense⟩
  have he:closure U=region A.D (closure V) R.G:=
    actual_region_closure_eq D (hJ.isBounded.isCompact_closure) hVB
  have hComp:IsCompact (closure U):=he.symm ▸ actual_region_compact R.maps R.proper hJ.isBounded.isCompact_closure hVB
  have hCl:closure U⊆A.D:=he.symm ▸ inter_subset_left
  have hUi:interior (closure U)=U:=by
    refine subset_antisymm ?_ (interior_maximal subset_closure hUo)
    intro z hz
    have hzD:z∈A.D:=hCl (interior_subset hz)
    have hIm:IsOpen (R.G '' interior (closure U)):=actual_sewn_return_open D _ (interior_subset.trans hCl) isOpen_interior
    have hSub:R.G '' interior (closure U)⊆closure V:=by
      rintro _ ⟨v,hv,rfl⟩
      exact ((he ▸ interior_subset hv):v∈region A.D (closure V) R.G).2
    have hVint:interior (closure V)=V:=by
      have hJc:=hJ.isJordanCurve_frontier
      have hInside:=hJc.eq_filledHull_sdiff_of_isOpen_of_isBounded hJ.isOpen hJ.isBounded
      conv_lhs=>rw[hInside,hJc.closure_filledHull_sdiff,hJc.interior_filledHull]
      exact hInside.symm
    exact ⟨hzD,hVint ▸ interior_maximal hSub hIm (mem_image_of_mem _ hz)⟩
  have hVf:IsPreconnected (closure V)ᶜ:=by
    have hJc:=hJ.isJordanCurve_frontier
    have hInside:=hJc.eq_filledHull_sdiff_of_isOpen_of_isBounded hJ.isOpen hJ.isBounded
    rw[hInside,hJc.closure_filledHull_sdiff]
    exact (TauCeti.isConnected_compl_filledHull (by simp[Complex.rank_real_complex]) hJc.isCompact.isBounded).isPreconnected
  obtain ⟨a,ha⟩:=hUc.nonempty
  have haZ:a∈region A.D (closure V) R.G:=he ▸ subset_closure ha
  have hCC:closure U=connectedComponentIn (region A.D (closure V) R.G) a:=by
    rw[←he]
    exact ((hUc.isPreconnected.closure.subset_connectedComponentIn (subset_closure ha) subset_rfl)).antisymm (connectedComponentIn_subset _ _)
  have hFull:IsPreconnected (closure U)ᶜ:=by
    rw[hCC]
    exact actual_relative_compact_component_full A.Dopen A.Dbounded
      (bounded_simplyConnected_full A.Dopen A.Dsimply A.Dbounded)
      R.diff.continuousOn (actual_sewn_return_open D) R.maps R.proper hJ.isBounded.isCompact_closure hVf hVB haZ
  have hUfull:IsPreconnected Uᶜ:=by
    rw[←hUi,←closure_compl]
    exact hFull.closure
  exact ⟨hUo,hUc,hComp,hCl,he,hFull,hUi,
    actual_full_target_simplyConnected hUo hUc.isPreconnected (A.Dbounded.subset inter_subset_left) hUfull hUc.nonempty⟩
end GeneralMultibrot.ActualALSewnOuterInverse
