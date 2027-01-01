/- Actual finite end bijection of a punctured plane homeomorphism
preserving bounded sets in both directions. Exact inverse singleton
mark correspondence from composition on true punctured disks.
Reconstructed proof source; fresh kernel check pending. -/
module
public import GeneralMultibrot.ActualPrimitivePuncturedPlaneEnds
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open Function hiding extend
open scoped Classical
open GeneralMultibrot.ActualPrimitiveMarkedCollapse GeneralMultibrot.ActualPrimitiveCoherentRootStep
open GeneralMultibrot.ActualPrimitivePuncturedPlaneEnds
namespace GeneralMultibrot.ActualPrimitivePuncturedEndEquiv
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

/-- The identity on a finite-punctured plane cannot tend to a
different finite marked point at one of its punctures. -/
theorem actual_end_unique_mark {n:ℕ}{x:Fin n→ℂ}(hx:Injective x)
    {i j:Fin n}{f:ℂ→ℂ}(hId:EqOn f id (range x)ᶜ)
    (hE:EndTo {x i} {x j} f):i=j:=by
  obtain ⟨r,hr,hDis⟩:=actual_finite_separation x hx
  by_contra hne
  obtain ⟨U,hU,hSub,hF⟩:=hE (ball (x j) r) isOpen_ball (singleton_subset_iff.2 (mem_ball_self hr))
  obtain ⟨δ,hδ,hδU⟩:=Metric.mem_nhds_iff.1 (hU.mem_nhds (hSub (mem_singleton _)))
  let s:=min r δ
  have hs:0<s:=lt_min hr hδ
  obtain ⟨z,hz⟩:=punctured_positive_ball (x:=x i) hs
  have hzR:z∈ball (x i) r:=ball_subset_ball (min_le_left _ _) hz.1
  have hzX:z∈(range x)ᶜ:=by
    rintro ⟨k,hk⟩
    by_cases he:k=i
    · exact hz.2 (he▸hk.symm)
    · exact disjoint_left.1 (hDis he) (hk▸mem_ball_self hr) hzR
  have hzJ:f z∈ball (x j) r:=hF ⟨hδU (ball_subset_ball (min_le_right _ _) hz.1),hz.2⟩
  have hj:z∈ball (x j) r:=by change id z∈ball (x j) r;rw[←hId hzX];exact hzJ
  exact disjoint_left.1 (hDis hne) hzR hj

theorem actual_punctured_end_equiv {n m:ℕ}{x:Fin n→ℂ}{y:Fin m→ℂ}
    (hx:Injective x)(hy:Injective y)(H:↥((range x)ᶜ)≃ₜ↥((range y)ᶜ))
    (hF:BoundedOn (extend H) (range x)ᶜ)(hB:BoundedOn (extend H.symm) (range y)ᶜ):
    ∃e:Fin n≃Fin m,
      (∀i,EndTo {x i} {y (e i)} (extend H))∧
      (∀j,EndTo {y j} {x (e.symm j)} (extend H.symm)):=by
  choose f hf using fun i=>actual_puncture_end hx hy H hF i
  choose g hg using fun j=>actual_puncture_end hy hx H.symm hB j
  have hLeft(i:Fin n):g (f i)=i:=by
    -- Intersect the actual source neighborhoods with a small
    -- disk avoiding every other puncture before composing.
    obtain ⟨r,hr,hDis⟩:=actual_finite_separation x hx
    have hMap:MapsTo (extend H) (ball (x i) r\{x i}) ({y (f i)}ᶜ):=by
      intro z hz
      have hzX:z∈(range x)ᶜ:=by
        rintro ⟨k,hk⟩
        by_cases he:k=i
        · exact hz.2 (he▸hk.symm)
        · exact disjoint_left.1 (hDis he) (hk▸mem_ball_self hr) hz.1
      rw[extend_at H hzX]
      exact fun he=>(H ⟨z,hzX⟩).2 ⟨f i,(mem_singleton_iff.1 he).symm⟩
    have hE:EndTo {x i} {x (g (f i))} (extend H.symm∘extend H):=by
      intro V hV hV'
      obtain ⟨W,hW,hW',hGW⟩:=hg (f i) V hV hV'
      obtain ⟨U,hU,hU',hFU⟩:=hf i W hW hW'
      refine ⟨U∩ball (x i) r,hU.inter isOpen_ball,?_,?_⟩
      · exact subset_inter hU' (singleton_subset_iff.2 (mem_ball_self hr))
      · intro z hz
        exact hGW ⟨hFU ⟨hz.1.1,hz.2⟩,hMap ⟨hz.1.2,hz.2⟩⟩
    have hId:EqOn (extend H.symm∘extend H) id (range x)ᶜ:=by
      intro z hz
      change extend H.symm (extend H z)=z
      rw[extend_at H hz,extend_at H.symm (H ⟨z,hz⟩).2,H.symm_apply_apply]
    exact (actual_end_unique_mark hx hId hE).symm
  have hRight(j:Fin m):f (g j)=j:=by
    obtain ⟨r,hr,hDis⟩:=actual_finite_separation y hy
    have hMap:MapsTo (extend H.symm) (ball (y j) r\{y j}) ({x (g j)}ᶜ):=by
      intro z hz
      have hzY:z∈(range y)ᶜ:=by
        rintro ⟨k,hk⟩
        by_cases he:k=j
        · exact hz.2 (he▸hk.symm)
        · exact disjoint_left.1 (hDis he) (hk▸mem_ball_self hr) hz.1
      rw[extend_at H.symm hzY]
      exact fun he=>(H.symm ⟨z,hzY⟩).2 ⟨g j,(mem_singleton_iff.1 he).symm⟩
    have hE:EndTo {y j} {y (f (g j))} (extend H∘extend H.symm):=by
      intro V hV hV'
      obtain ⟨W,hW,hW',hFW⟩:=hf (g j) V hV hV'
      obtain ⟨U,hU,hU',hGU⟩:=hg j W hW hW'
      refine ⟨U∩ball (y j) r,hU.inter isOpen_ball,?_,?_⟩
      · exact subset_inter hU' (singleton_subset_iff.2 (mem_ball_self hr))
      · intro z hz
        exact hFW ⟨hGU ⟨hz.1.1,hz.2⟩,hMap ⟨hz.1.2,hz.2⟩⟩
    have hId:EqOn (extend H∘extend H.symm) id (range y)ᶜ:=by
      intro z hz
      change extend H (extend H.symm z)=z
      rw[extend_at H.symm hz,extend_at H (H.symm ⟨z,hz⟩).2,H.apply_symm_apply]
    exact (actual_end_unique_mark hy hId hE).symm
  exact ⟨⟨f,g,hLeft,hRight⟩,hf,hg⟩

end GeneralMultibrot.ActualPrimitivePuncturedEndEquiv
