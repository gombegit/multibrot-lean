/- Actual target residual nilpotence follows from freeness of the
finite punctured plane fundamental group and residual detection
on free words. This adapter does not replace a physical model
with an abstract winding vector. -/
module
public import GeneralMultibrot.ActualB13FreeFinitePuncturedPlane
public import GeneralMultibrot.ActualB13FiniteLandedFamilyMaps
public import GeneralMultibrot.ActualB13FreeGroupResidualNilpotence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd

universe u

theorem actual_residual_of_freeGroup_detection
    (hFree:∀ (A:Type u)(w:FreeGroup A),
      (∀k:ℕ,w∈(⊤:Subgroup (FreeGroup A)).lowerCentralSeries k)→w=1)
    (G:Type u)[Group G][IsFreeGroup G](g:G)
    (hg:∀k:ℕ,g∈(⊤:Subgroup G).lowerCentralSeries k):
    g=1:=by
  let e:FreeGroup (IsFreeGroup.Generators G)≃*G:=IsFreeGroup.mulEquiv G
  have h:∀k:ℕ,e.symm g∈(⊤:Subgroup (FreeGroup (IsFreeGroup.Generators G))).lowerCentralSeries k:=by
    intro k
    have hm:e.symm g∈((⊤:Subgroup G).lowerCentralSeries k).map e.symm.toMonoidHom:=
      ⟨g,hg k,rfl⟩
    rw[Subgroup.map_lowerCentralSeries] at hm
    exact Subgroup.lowerCentralSeries_mono k le_top hm
  have hw:e.symm g=1:=hFree _ _ h
  exact e.symm.injective (hw.trans e.symm.map_one.symm)

theorem actual_finite_punctured_plane_residual
    (hFree:∀ (A:Type)(w:FreeGroup A),
      (∀k:ℕ,w∈(⊤:Subgroup (FreeGroup A)).lowerCentralSeries k)→w=1)
    {P:Set ℂ}(hP:P.Finite)(p:↥Pᶜ)(g:FundamentalGroup ↥Pᶜ p)
    (hg:∀k:ℕ,g∈(⊤:Subgroup (FundamentalGroup ↥Pᶜ p)).lowerCentralSeries k):
    g=1:=by
  haveI:IsFreeGroup (FundamentalGroup ↥Pᶜ p):=actual_free_pi1_finite_punctured_plane hP p
  exact actual_residual_of_freeGroup_detection hFree _ g hg

/-- Full physical family upgrade. The sole separate input is the
pure algebra theorem of residual detection on free words. -/
theorem actual_finite_landed_family_upgrade_of_free_detection {n:ℕ}
    (hFree:∀ (A:Type)(w:FreeGroup A),
      (∀k:ℕ,w∈(⊤:Subgroup (FreeGroup A)).lowerCentralSeries k)→w=1)
    (x y:Fin n→ℂ)(hX:Injective x)(hY:Injective y)
    {p p':ℂ}(hp:p∉range x)(hp':p'∉range y)
    (F J:BasedComplementMap (range x)ᶜ (range y)ᶜ ⟨p,hp⟩ ⟨p',hp'⟩)
    (hF:NoWanderingDomains.SensePreserving F.F)(hJ:NoWanderingDomains.SensePreserving J.F)
    (hFx:∀i,F.F (x i)=y i)(hJx:∀i,J.F (x i)=y i)
    (g e e':Fin n→ℝ→ℂ)(hG:∀i,LandedPath (range x)ᶜ p (x i) (g i))
    (hE:∀i,LandedPath (range x)ᶜ p (x i) (e i))
    (hRef:∀i,Lnd (range y)ᶜ (F.F∘g i) (J.F∘g i))
    (hTrue:∀i,Lnd (range y)ᶜ (F.F∘e i) (e' i)):
    ∀i,Lnd (range y)ᶜ (J.F∘e i) (e' i):=
  actual_finite_landed_true_family_upgrade x y hX hY hp hp' F J hF hJ hFx hJx
    g e e' hG hE hRef hTrue
    (actual_finite_punctured_plane_residual hFree (finite_range y) ⟨p',hp'⟩)

/-- The residual input is discharged by the integral run-matrix detector. -/
theorem actual_finite_landed_family_upgrade_unconditional {n:ℕ}
    (x y:Fin n→ℂ)(hX:Injective x)(hY:Injective y)
    {p p':ℂ}(hp:p∉range x)(hp':p'∉range y)
    (F J:BasedComplementMap (range x)ᶜ (range y)ᶜ ⟨p,hp⟩ ⟨p',hp'⟩)
    (hF:NoWanderingDomains.SensePreserving F.F)(hJ:NoWanderingDomains.SensePreserving J.F)
    (hFx:∀i,F.F (x i)=y i)(hJx:∀i,J.F (x i)=y i)
    (g e e':Fin n→ℝ→ℂ)(hG:∀i,LandedPath (range x)ᶜ p (x i) (g i))
    (hE:∀i,LandedPath (range x)ᶜ p (x i) (e i))
    (hRef:∀i,Lnd (range y)ᶜ (F.F∘g i) (J.F∘g i))
    (hTrue:∀i,Lnd (range y)ᶜ (F.F∘e i) (e' i)):
    ∀i,Lnd (range y)ᶜ (J.F∘e i) (e' i):=
  actual_finite_landed_family_upgrade_of_free_detection
    (fun A w hw=>actual_freeGroup_residually_nilpotent w hw)
    x y hX hY hp hp' F J hF hJ hFx hJx g e e' hG hE hRef hTrue

end GeneralMultibrot.ActualNormalizedFilledEnd
