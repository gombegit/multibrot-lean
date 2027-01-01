/- The actual inverse of a selected star's physical return is
pinned at its true divider. A continuous section of a genuine
cover over the star covers its entire inverse component; the
selected periodic reference class therefore cannot land on
another divider over the same target. -/
module
public import GeneralMultibrot.ActualDLPeriodicReferenceStar
public import GeneralMultibrot.ActualDLReferenceStarConnectors
public import GeneralMultibrot.CanonicalActualStarClassLift

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2300000

/-- A genuine continuous inverse section of a physical cover
onto an open connected star fills the entire selected component.
Only the actual covering relation is used, not a global univalent
physical projection. -/
theorem actual_H4_inverse_section_component {X Y D:Set ℂ}{F L:ℂ→ℂ}
    (hX:IsOpen X)(hD:IsOpen D)(hDY:D⊆Y)(hDcon:IsPreconnected D)
    (hFM:MapsTo F X Y)(hFc:ContinuousOn F X)(hCov:IsCoveringMap hFM.restrict)
    (hLc:ContinuousOn L D)(hLm:MapsTo L D X)(hFL:∀z∈D,F (L z)=z)
    {z:ℂ}(hz:z∈D):
    L '' D=connectedComponentIn (X∩F⁻¹'D) (L z):=by
  let U:=X∩F⁻¹'D
  have hU:IsOpen U:=hFc.isOpen_inter_preimage hX hD
  have hLsub:L '' D⊆U:=by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨hLm hv,by change F (L v)∈D;rw [hFL _ hv];exact hv⟩
  have hLz:L z∈L '' D:=mem_image_of_mem _ hz
  have hC:IsPreconnected (L '' D):=hDcon.image _ hLc
  refine subset_antisymm (hC.subset_connectedComponentIn hLz hLsub) ?_
  intro w hw
  have hLzU:L z∈U:=hLsub hLz
  have hCo:IsOpen (connectedComponentIn U (L z)):=hU.connectedComponentIn
  have hCc:IsConnected (connectedComponentIn U (L z)):=isConnected_connectedComponentIn_iff.mpr hLzU
  obtain ⟨γ,hγ⟩:=(hCo.isConnected_iff_isPathConnected.mp hCc).joinedIn
    (L z) (mem_connectedComponentIn hLzU) w hw
  have hγU(t:I):γ t∈U:=connectedComponentIn_subset _ _ (hγ t)
  let α:I→X:=fun t=>⟨γ t,(hγU t).1⟩
  let β:I→X:=fun t=>⟨L (F (γ t)),hLm (hγU t).2⟩
  have hα:Continuous α:=γ.continuous.subtype_mk _
  have hβ:Continuous β:=(hLc.comp_continuous
    (hFc.comp_continuous γ.continuous (fun t=>(hγU t).1)) (fun t=>(hγU t).2)).subtype_mk _
  have hComp:hFM.restrict∘α=hFM.restrict∘β:=funext fun t=>Subtype.ext (hFL _ (hγU t).2).symm
  have h0:α 0=β 0:=Subtype.ext (by change γ 0=L (F (γ 0));rw [γ.source,hFL _ hz])
  have he:=hCov.eq_of_comp_eq hα hβ hComp (0:I) h0
  have hwD:F w∈D:=by
    have he:F (γ 1)∈D:=(hγU 1).2
    simpa only [γ.target] using he
  refine ⟨F w,hwD,?_⟩
  have h1:=congrArg Subtype.val (congrFun he 1)
  simpa only [α,β,γ.target] using h1.symm

/-- The actual physical inverse section induced by the chosen
aligned periodic class and chosen original star lift is the
one through the fixed divider. The original star reference
need not itself pass through that divider. -/
theorem actual_H4_marked_inverse_section_pinned {ι κ:Type*}
    {X Y D:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys X N P h)(HT:Sys Y M Q k)(a:Arc P h)(b:Arc Q k)
    {F:ℂ→ℂ}(C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (hX:IsOpen X)(hD:IsOpen D)(hDY:D⊆Y)(hDcon:IsPreconnected D)
    (hFM:MapsTo F X Y)(hFc:ContinuousOn F X)(hCov:IsCoveringMap hFM.restrict)
    {L:ℂ→ℂ}(hLc:ContinuousOn L D)(hLm:MapsTo L D (S (k b.e)))
    (hLP:∀z∈D,Q b.e (L z)=z)
    {u z:ℂ}(hu:u∈D)(hz:z∈D)(hzX:z∈X)(hFz:F z=z)
    (hComp:P a.e (C.R (L u))∈connectedComponentIn (X∩F⁻¹'D) z):
    P a.e (C.R (L z))=z:=by
  let g:ℂ→ℂ:=fun w=>P a.e (C.R (L w))
  have hgm:MapsTo g D X:=(HS.af a.e).maps.comp (C.Rm.comp hLm)
  have hgc:ContinuousOn g D:=(HS.af a.e).diff.continuousOn.comp
    (C.Rd.continuousOn.comp hLc hLm) (C.Rm.comp hLm)
  have hgF(v:ℂ)(hv:v∈D):F (g v)=v:=by
    change F (P a.e (C.R (L v)))=v
    rw [←C.phys _ (C.Rm (hLm hv)),C.TR _ (hLm hv),hLP _ hv]
  have hEq:=actual_H4_inverse_section_component hX hD hDY hDcon hFM hFc hCov hgc hgm hgF hu
  have hzC:z∈connectedComponentIn (X∩F⁻¹'D) (g u):=by
    rw [←connectedComponentIn_eq (show g u∈connectedComponentIn (X∩F⁻¹'D) z from hComp)]
    exact mem_connectedComponentIn ⟨hzX,by change F z∈D;rw [hFz];exact hz⟩
  rw [←hEq] at hzC
  obtain ⟨v,hv,hvz⟩:=hzC
  have hvz':v=z:=(hgF _ hv).symm.trans ((congrArg F hvz).trans hFz)
  subst v
  exact hvz

end GeneralMultibrot.ActualDLRealAttachment
