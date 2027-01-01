/-
Private general-degree Multibrot AL3.0. The actual embedded
smaller source subdisk is the ENTIRE preimage of the actual
embedded target under the true marked proper return, by exact
equal regular degree and genuine cap fiber counts. The original
nested inclusion agrees with the local physical inclusion on
this subdisk, by the exact marked analytic lift uniqueness.
-/
module
public import GeneralMultibrot.ActualALPLRestrictionEmbedding

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualNestedFilledReturnSquare
open GeneralMultibrot.ActualFilledReturnCommutation
noncomputable section
namespace GeneralMultibrot.ActualALPLRestrictionExact
set_option maxHeartbeats 1900000

/-- No extra inverse sheet enters the smaller physical model:
the actual true proper return degree already exhausts all
regular fibers, and all exceptional cap fibers are in the
same embedded source compact neighborhood. -/
theorem actual_AL_complete_embedded_preimage {V₀ V₁ Y₀ Y₁ K₀ K₁:Set ℂ}
    (E₀:FilledEnd (V₀\K₀) K₀)(E₁:FilledEnd (V₁\K₁) K₁)
    (A₀:FilledEnd Y₀ K₀)(A₁:FilledEnd Y₁ K₁)
    (J₀:NestedInclusion E₀ A₀)(J₁:NestedInclusion E₁ A₁)
    (hJ₁:InjOn J₁.G E₁.D)(hCap:A₁.C⊆J₁.G '' E₁.D)
    {F:ℂ→ℂ}{d:ℕ}(hd:0<d)(R:MarkedReturn E₁ E₀ F d)(S:MarkedReturn A₁ A₀ F d)
    (hK:K₁.Nonempty)(hF:MapsTo F K₁ K₀):
    A₁.D∩S.G ⁻¹'(J₀.G '' E₀.D)=J₁.G '' E₁.D:=by
  have hSq:=actual_nested_filled_return_square E₁ E₀ A₁ A₀ Subset.rfl Subset.rfl J₁ J₀ R S hK hF
  apply Subset.antisymm ?_ ?_
  · rintro z ⟨hz,v,hv,he⟩
    by_cases hzC:z∈A₁.C
    · exact hCap hzC
    · have hSz:S.G z∈A₀.D\A₀.C:=S.ann ⟨hz,hzC⟩
      have hvC:v∉E₀.C:=by
        intro hvC
        have hvK:v∈E₀.H '' K₀:=E₀.HC.symm ▸ hvC
        exact hSz.2 (he ▸ J₀.cap hvK)
      let U:Set ℂ:={x|x∈E₁.D∧R.G x=v}
      let V:Set ℂ:={x|x∈A₁.D∧S.G x=S.G z}
      have hU:U.ncard=d:=R.count _ ⟨hv,hvC⟩
      have hV:V.ncard=d:=S.count _ hSz
      have hFi:V.Finite:=Set.finite_of_ncard_ne_zero (by rw [hV];exact hd.ne')
      have hSub:J₁.G '' U⊆V:=by
        rintro w ⟨x,hx,rfl⟩
        refine ⟨J₁.maps hx.1,?_⟩
        change S.G (J₁.G x)=S.G z
        rw [show S.G (J₁.G x)=J₀.G (R.G x) from hSq hx.1,hx.2,he]
      have hNU:(J₁.G '' U).ncard=d:=by
        rw [(hJ₁.mono (show U⊆E₁.D from fun _ hx=>hx.1)).ncard_image,hU]
      have hEq:J₁.G '' U=V:=Set.eq_of_subset_of_ncard_le hSub (by rw [hV,hNU]) hFi
      have hzV:z∈V:=⟨hz,rfl⟩
      exact image_mono (show U⊆E₁.D from fun _ hx=>hx.1) (hEq.symm ▸ hzV)
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨J₁.maps hx,R.G x,R.maps hx,(hSq hx).symm⟩

/-- The true global earlier inclusion agrees with local planar
inclusion through the actual embedded subrestriction and its
one physical cap anchor. -/
theorem actual_AL_embedded_inclusion_square {V₀ V₁ Y₀ Y₁ K₀ K₁:Set ℂ}
    (E₀:FilledEnd (V₀\K₀) K₀)(E₁:FilledEnd (V₁\K₁) K₁)
    (A₀:FilledEnd Y₀ K₀)(A₁:FilledEnd Y₁ K₁)
    (J₀:NestedInclusion E₀ A₀)(J₁:NestedInclusion E₁ A₁)
    (W₀:NestedInclusion E₁ E₀)(W:NestedInclusion A₁ A₀)
    (hK:K₀.Nonempty)(hKsub:K₀⊆K₁):
    EqOn (W.G∘J₁.G) (J₀.G∘W₀.G) E₁.D:=by
  obtain ⟨x,hx⟩:=hK
  let z:=E₁.H x
  have hz:E₁.H x∈E₁.D:=E₁.CD (E₁.HC ▸ mem_image_of_mem E₁.H (hKsub hx))
  have hL:W.G (J₁.G z)∈A₀.C:=by
    rw [show J₁.G z=A₁.H x from J₁.phys x (J₁.KO (hKsub hx))]
    exact W.cap (mem_image_of_mem _ hx)
  have hR:J₀.G (W₀.G z)∈A₀.C:=by
    exact J₀.cap (E₀.HC.symm ▸ W₀.cap (mem_image_of_mem _ hx))
  exact actual_filled_marked_compositions_equal A₀ E₁.Dsimply.isPathConnected.isConnected.isPreconnected
    (W.diff.continuousOn.comp J₁.diff.continuousOn J₁.maps)
    (J₀.diff.continuousOn.comp W₀.diff.continuousOn W₀.maps)
    (W.maps.comp J₁.maps) (fun v hv=>by
      change A₀.Q (W.G (J₁.G v))=A₀.Q (J₀.G (W₀.G v))
      rw [W.rel _ (J₁.maps hv),J₁.rel _ hv,J₀.rel _ (W₀.maps hv),W₀.rel _ hv])
    hz hL hR

end GeneralMultibrot.ActualALPLRestrictionExact
