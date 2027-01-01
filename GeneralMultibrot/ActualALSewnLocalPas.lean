/- Recovery reconstruction: true local passage replacement on the
actual sewn upper surface. Both original contact points retain the
same enlarged sheet, and the homotopy avoids all other fine open
islands. This is stronger than equality of symbolic visit labels. -/
module
public import GeneralMultibrot.ActualALSewnSkippedThinHomotopy
public import GeneralMultibrot.ActualALSewnUpperArch
public import GeneralMultibrot.RouteOrderG
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperCollarGeometry GeneralMultibrot.ActualALSewnUpperArch
open GeneralMultibrot.ActualALSewnSkippedThinHomotopy GeneralMultibrot.RouteOrder GeneralMultibrot.RouteArcCount
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths
namespace GeneralMultibrot.ActualALSewnLocalPas
set_option maxHeartbeats 3600000
local notation "I₀"=>unitInterval
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable {S₀:Type}[TopologicalSpace S₀]
variable (π:S₀→target R)(hπ:IsCoveringMap π)
variable [Finite (Isl Q π)]
variable {E:Set ℂ}{F:S₀→E}{g:E→target R}(hg:IsCoveringMap g)
variable (hF:Continuous F)(hEq:∀z,g (F z)=π z)
variable {n:ℕ}{U:Set ℂ}{K₀:Fin n→Set ℂ}
variable (C:PhysicalHoles U K₀)
variable {P:Option (Fin n)→ℂ→ℂ}{h:Option (Fin n)→ℝ}
variable (H:CanonicalIdeal.Sys (physicalDomain U K₀) (physicalF U K₀) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K₀) P h)
variable (hReg:physicalDomain U K₀⊆E)
variable (j:Fin n)(i:ZMod p)
variable {V:Set ℂ}(hV:IsOpen V)(hK:K₀ j⊆V)
variable (hMap:∀x:E,(x:ℂ)∈V → g x∈Q.large i)
variable (hFree:∀x:E,(x:ℂ)∈physicalDomain U K₀→∀v:ZMod p,(g x:ℂ)∉closure (M.V v))

/-- Every enlarged component is admissible when that one physical
island, and no others, is filled. -/
theorem actual_enlarged_admissible (I:Isl Q π):
    I.2.val⊆(arch Q π hπ).S {I}:=by
  intro z hz
  apply (Arch.mem_S (arch Q π hπ)).2
  refine ⟨mem_univ _,fun J hJ he=>?_⟩
  exact hJ (actual_component_mark_unique Q π J I he.1 hz)

include C H Ex hReg hV hK hπ hg hF hEq hMap hFree in
/-- A raw retained bridge may be an actual inside-disk interval or
a genuinely proper-trivial excursion of the same marked hole.
Both give the exact one-component passage in the physical arch. -/
theorem actual_local_skipped_pas
    (Γ:C(I₀,S₀))(γ:C(I₀,ℂ))(hΓ:∀u,(F (Γ u):ℂ)=γ u)
    (hStart:γ 0∈K₀ j)(hFinish:γ 1∈K₀ j)
    (hAlternative:(∀u,γ u∈K₀ j)∨
      ∃hγ:∀u:I₀,u≠0→u≠1→γ u∈physicalDomain U K₀,PTriv (gapPath γ hγ))
    (hEndpointOpen:∀v:ZMod p,(π (Γ 0):ℂ)∉M.V v∧(π (Γ 1):ℂ)∉M.V v):
    ∃I:Isl Q π,I.1=i∧Γ 0∈I.2.val∧Γ 1∈I.2.val∧
      (∀u:I₀,∀J:Isl Q π,Γ u∈fineClosed Q π J→J=I)∧
      ∃b:I₀→S₀,Continuous b∧(∀u,b u∈I.2.val)∧
        Hom ((arch Q π hπ).S {I}) {Γ 0} {Γ 1} b Γ:=by
  have hIn0:Γ 0∈islandRegion Q π i:=by
    change π (Γ 0)∈Q.large i
    rw[←hEq]
    exact hMap _ (hΓ 0 ▸ hK hStart)
  let I:Isl Q π:=islAt Q π i (Γ 0) hIn0
  have hI0:Γ 0∈I.2.val:=mem_connectedComponentIn hIn0
  refine ⟨I,rfl,hI0,?_⟩
  rcases hAlternative with hStay|⟨hγ,hTriv⟩
  · have hRange:range Γ⊆islandRegion Q π i:=by
      rintro z ⟨u,rfl⟩
      change π (Γ u)∈Q.large i
      rw[←hEq]
      exact hMap _ (hΓ u ▸ hK (hStay u))
    have hI(u:I₀):Γ u∈I.2.val:=
      (isPreconnected_range Γ.continuous).subset_connectedComponentIn (mem_range_self 0) hRange (mem_range_self u)
    refine ⟨?_,?_,?_⟩
    · exact hI 1
    · intro u J hJ
      exact actual_component_mark_unique Q π J I hJ.1 (hI u)
    · exact ⟨Γ,Γ.continuous,hI,Hom.refl Γ.continuous (fun u=>actual_enlarged_admissible Q π hπ I (hI u)) rfl rfl⟩
  · obtain ⟨W,hW0,hFix,hThin,hInside⟩:=actual_thin_trivial_upper_homotopy C H Ex hReg j hV hK
      hπ hg hF hEq hMap Γ γ hΓ hγ hStart hFinish hTriv
    have hI1:Γ 1∈I.2.val:=by rw[←(hFix 1).2];exact hInside 1
    refine ⟨?_,?_,?_⟩
    · exact hI1
    · intro u J hJ
      rcases eq_or_ne u 0 with rfl|hu
      · exact actual_component_mark_unique Q π J I hJ.1 hI0
      rcases eq_or_ne u 1 with rfl|hu'
      · exact actual_component_mark_unique Q π J I hJ.1 hI1
      exfalso
      have hM:(F (Γ u):ℂ)∈physicalDomain U K₀:=hΓ u ▸ hγ u hu hu'
      exact hFree _ hM J.1 (by rw[hEq];exact hJ.2)
    · let b:I₀→S₀:=fun u=>W (1,u)
      have hb:Continuous b:=W.continuous.comp (continuous_const.prodMk continuous_id)
      refine ⟨b,hb,hInside,?_⟩
      have hAllow(su:I₀×I₀):W su∈(arch Q π hπ).S {I}:=by
        apply (Arch.mem_S (arch Q π hπ)).2
        refine ⟨mem_univ _,?_⟩
        intro J hJ hM
        have hBad:(π (W su):ℂ)∈M.V J.1:=hM.2
        rw[←hEq] at hBad
        rcases hThin su.1 su.2 with hx|hx
        · exact hFree _ hx J.1 (subset_closure hBad)
        · simp only[mem_insert_iff,mem_singleton_iff] at hx
          rcases hx with hx|hx
          · have he:(F (W su):ℂ)=(F (Γ 0):ℂ):=hx.trans (hΓ 0).symm
            exact (hEndpointOpen J.1).1 (by rw[←hEq,←Subtype.ext he]; exact hBad)
          · have he:(F (W su):ℂ)=(F (Γ 1):ℂ):=hx.trans (hΓ 1).symm
            exact (hEndpointOpen J.1).2 (by rw[←hEq,←Subtype.ext he]; exact hBad)
      have hHom:Hom ((arch Q π hπ).S {I}) {Γ 0} {Γ 1} (fun y=>W (0,y)) b:=Hom.of_map W.continuous hAllow
        (fun s=>(hFix s).1) (fun s=>(hFix s).2)
      rw [show (fun y=>W (0,y))=(Γ:I₀→S₀) from funext hW0] at hHom
      exact hHom.symm
end GeneralMultibrot.ActualALSewnLocalPas
