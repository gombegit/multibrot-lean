/- Recovery reconstruction: proper source end identification for
the actual upper segments. Every selected complete source end is
derived from ordinary physical compact exhaustion. Local enlarged
component comparison then pins the exact fine disk, not only phase. -/
module
public import GeneralMultibrot.ActualALSewnLargeTailMarks
public import GeneralMultibrot.ActualALSewnUpperFrameAtlas
public import GeneralMultibrot.ActualALUpperDownProjection
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperCollarGeometry GeneralMultibrot.ActualALSewnUpperArch
open GeneralMultibrot.ActualALSewnUpperFrameLabels GeneralMultibrot.ActualALSewnUpperFrameDownGeometry
open GeneralMultibrot.ActualALSewnLargeTailMarks GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALSewnThinFiberBound GeneralMultibrot.ActualALProperThinComponents
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualPrimitiveNestedIslandCover GeneralMultibrot.ActualPrimitiveProperEndExhaustion
open GeneralMultibrot.PrimitiveActualLocalMonodromy GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALUpperProperSegments
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualALSewnUpperFullTails
set_option maxHeartbeats 3600000
variable {d t e p τ m:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable [LocallyPathConnectedSpace (target R)]
variable {n:ℕ}(u:Fin (n+1)≃Sheet w)
variable (Es:Fin m≃Disk D w M)
def downIndex (I:Isl Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u)):Fin m:=Es.symm (down Q u I)
variable (V:Set ℂ)
variable (Cs:PhysicalHoles (region A.D V R.G) (fun j:Fin m=>closedDisk D w M (Es j)))
variable {Ps:Option (Fin m)→ℂ→ℂ}{hs:Option (Fin m)→ℝ}
variable (Hs:Sys (physicalDomain (region A.D V R.G) (fun j:Fin m=>closedDisk D w M (Es j))) (physicalF (region A.D V R.G) (fun j:Fin m=>closedDisk D w M (Es j))) Ps hs)(Ls:LowSystem Hs)
variable (Exs:EndExhaustion (U:=(region A.D V R.G)) (K:=(fun j:Fin m=>closedDisk D w M (Es j))) Ps hs)
variable {X:Type}[TopologicalSpace X](E:MarkedEnds X (Isl Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u)))
variable (J₀:X→Regular u)(F:X→(physicalDomain (region A.D V R.G) (fun j:Fin m=>closedDisk D w M (Es j))))(hFp:IsProperMap F)
variable (hCoord:∀x,(F x:ℂ)=(factor u (J₀ x)).val)
variable (hNear:∀I x,x∈E.near (some I)→J₀ x∈I.2.val)
variable (hONear:∀x,x∈E.near none→∀i:ZMod p,(GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) (J₀ x)∉Q.large i)
variable (W:ZMod p→Set ℂ)(hW:∀i,IsOpen (W i))
variable (hLarge:∀i,Q.large i=Subtype.val⁻¹'W i)
variable (hClosed:∀i,closure (M.V i)⊆W i)
variable (hBuf:∀i,∃C:Set ℂ,IsCompact C∧C⊆V∧W i⊆C)
variable (hVB:V⊆B.D)
variable (hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))
variable (hJV:∀i,closure (M.V i)⊆B.D)
variable (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)

include Cs Hs Ls Exs hFp hCoord hNear hONear hW hLarge hClosed hBuf hVB hd hJ hJV hReg in
/-- True source low strip labels pin exactly the upper island
projection, including the unique outer end. -/
theorem actual_projected_source_full_low (β:ActualALUpperProperSegments.J→X)
    (hp:IsProperMap β)(a:Option (Isl Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u)))
    (ha:∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→β t∈E.near a):
    ∀ε>0,∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→
      (F (β t):ℂ)∈Ps (a.map (downIndex Q u Es)) '' S ε:=by
  let γ:ActualALUpperProperSegments.J→(physicalDomain (region A.D V R.G) (fun j:Fin m=>closedDisk D w M (Es j))):=F∘β
  obtain ⟨j,k,hLow,_⟩:=actual_physical_proper_path_ends Cs Hs Exs Ls γ (hFp.comp hp)
  have hj:j=a.map (downIndex Q u Es):=by
    cases j with
    | none=>
      cases a with
      | none=>rfl
      | some I=>
        obtain ⟨C,hCc,hCV,hWC⟩:=hBuf I.1
        let U':=region A.D C R.G
        have hUc:IsCompact U':=actual_region_compact R.maps R.proper hCc (hCV.trans hVB)
        have hUs:U'⊆region A.D V R.G:=inter_subset_inter_right _ (preimage_mono hCV)
        have hFil:U'ᶜ∈physicalF (region A.D V R.G) (fun j:Fin m=>closedDisk D w M (Es j)) none:=⟨U',hUs,hUc,subset_rfl⟩
        obtain ⟨δ,hδ,hD⟩:=(Hs.af none).low U'ᶜ hFil
        obtain ⟨r,hr,hR⟩:=hLow (min δ (hs none)) (lt_min hδ (Hs.pos none))
        obtain ⟨s,hS,hS'⟩:=ha
        obtain ⟨t,ht,ht'⟩:=choose_small hr hS
        obtain ⟨z,hz,he⟩:=hR t ht
        have hNo:(γ t:ℂ)∉U':=he ▸ hD z (S_mono (min_le_right _ _) hz)
          (hz.2.trans_le (min_le_left _ _))
        have hIn:=actual_island_component_sub Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) I (hNear I _ (hS' t ht'))
        have hW:((GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) (J₀ (β t))).val∈W I.1:=by
          change (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) (J₀ (β t))∈Q.large I.1 at hIn
          rw[hLarge] at hIn
          exact hIn
        have hG:R.G (γ t:ℂ)=((GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) (J₀ (β t))).val:=by
          change R.G (F (β t):ℂ)=_
          rw[hCoord]
          rfl
        exact False.elim (hNo ⟨(γ t).property.1.1,show R.G (γ t:ℂ) ∈ C from hG.symm ▸ hWC hW⟩)
    | some j=>
      let i:=ov D w M (Es j)
      let a₀:=diskRep D w M (Es j)
      have hD:dk D w M i a₀=Es j:=diskRep_spec D w M (Es j)
      let β₀:ActualALUpperProperSegments.J→source R:=fun t=>factor u (J₀ (β t))
      have hL:∀ε>0,∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→
          (β₀ t:ℂ)∈Ps (some j) '' S ε:=by
        intro ε hε
        obtain ⟨r,hr,hR⟩:=hLow ε hε
        exact ⟨r,hr,fun t ht=>by change (factor u (J₀ (β t))).val∈Ps (some j) '' S ε;rw[←hCoord];exact hR t ht⟩
      have hAF:AF (physicalDomain (region A.D V R.G) (fun j:Fin m=>closedDisk D w M (Es j))) (𝓝ˢ (closedDisk D w M (dk D w M i a₀))) (Ps (some j)) (hs (some j)):=by
        rw[hD]
        exact Hs.af (some j)
      obtain ⟨r,hr,hR⟩:=actual_full_low_same_enlarged D w M Q W hW hLarge hClosed hd hJ hJV hReg i a₀ hAF β₀ hL
      obtain ⟨s,hS,hS'⟩:=ha
      obtain ⟨t,ht,ht'⟩:=choose_small hr hS
      have hB:=hR t ht
      have hPi:(GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) (J₀ (β t))∈Q.large i:=connectedComponentIn_subset ((proj R)⁻¹'Q.large i) _ hB
      cases a with
      | none=>exact False.elim (hONear _ (hS' t ht') i hPi)
      | some I=>
        have hJI:J₀ (β t)∈I.2.val:=hNear I _ (hS' t ht')
        have hPj:(GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) (J₀ (β t))∈Q.large I.1:=actual_island_component_sub Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) I hJI
        have hPhase:I.1=i:=by
          by_contra hne
          exact disjoint_left.1 (Q.disj hne) hPj hPi
        obtain ⟨a₁,hM,hBig⟩:=actual_down_regular_membership Q u I
        have hBB:=hBig _ hJI
        -- Component equality follows at their common actual physical
        -- source point, then the true clamp reflects the smaller disk.
        have hC:(sheetAt D w M i a₀)∈connectedComponentIn ((proj R)⁻¹'Q.large i)
          (sheetAt D w M i a₁):=by
          have hBB':β₀ t∈connectedComponentIn ((proj R)⁻¹'Q.large i) (sheetAt D w M i a₁):=by
            rw[←hPhase]
            exact hBB
          rw[connectedComponentIn_eq hBB',←connectedComponentIn_eq hB]
          exact mem_connectedComponentIn (Q.smallSub i (by rw[actual_sheetAt_proj];exact (M.x _).property))
        obtain ⟨T,h0,hInto,h1,hPres⟩:=Q.clamp i
        have hSm(a:Sheet w):proj R (sheetAt D w M i a)∈GeneralMultibrot.ActualALSewnEnlargedIslandRank.small D w M i:=by
          rw[actual_sheetAt_proj]
          exact (M.x _).property
        have hC':sheetAt D w M i a₀∈diskSet D w M i a₁:=
          actual_nested_component_reflect D.cover (Q.smallSub i) (Q.largeOpen i) T h0 h1 hPres
            (hSm a₁) (hSm a₀) hC
        letI : LocallyPathConnectedSpace (source R) := D.sourceOpen.locallyPathConnectedSpace
        have hEq:dk D w M i a₁=dk D w M i a₀:=(dk_eq D w M i a₁ a₀).2
          ((commonLocal_orbit_iff_component D.cover (actual_localRegion_open D w M i) (M.x i) (M.γ i) a₁ a₀).2 hC')
        have hI:down Q u I=Es j:=hM.trans ((congrArg (fun k=>dk D w M k a₁) hPhase).trans (hEq.trans hD))
        change some j=some (downIndex Q u Es I)
        rw[downIndex,hI,Equiv.symm_apply_apply]
  rw[←hj]
  exact hLow

end GeneralMultibrot.ActualALSewnUpperFullTails
