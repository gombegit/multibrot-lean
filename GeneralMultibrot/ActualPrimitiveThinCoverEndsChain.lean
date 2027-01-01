/- Literal Galois thin covering surfaces, and genuine proper end exhaustions. -/
module
public import GeneralMultibrot.ActualPrimitiveSkippedUpperBridge
public import GeneralMultibrot.ActualPrimitiveProjectedNontrivial
public import GeneralMultibrot.ActualPrimitivePreparedPrefixLift
public import GeneralMultibrot.ActualPrimitiveTrimmedEndGeometryChain
public import GeneralMultibrot.PrimitiveProperHomotopyTails
@[expose] public section
section
/- Verbatim originally uncompiled ActualPrimitiveThinFactorSurface SHA256 8453f261b5297e071d7ffacdfbe14171043e6338438465929e0fc1766b19415b. -/
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualPrimitivePreparedSource GeneralMultibrot.ActualPrimitiveSkippedUpperBridge
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualPrimitiveThinFactorSurface
set_option maxHeartbeats 3400000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {w Wout Cerr:ℝ}{A:Arcs p 1 w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:Prepared (τ:=τ) (c:=c) hd C H D A b hneq)
local notation "X₀"=>regularTarget (d:=d) c (τ*p) U
local notation "E₀"=>regularSource (d:=d) c (τ*p) U
local notation "π₀"=>regularProjection (d:=d) c (τ*p) U

def Vreg:Set X₀:=Subtype.val ⁻¹' trimmed H Q.L Q.r
def Ereg:Set E₀:=π₀ ⁻¹' Vreg Q

theorem actual_trim_subset_regular:trimmed H Q.L Q.r⊆X₀:=by
  intro z hz
  exact ⟨hz.1.1,fun hC=>hz.1.2 (ActualPrimitivePreparedIslandClamp.actual_values_in_cores Q hC)⟩

/-- Actual regular-subtype target and literal trimmed physical plane
are exactly homeomorphic by the physical coordinate. -/
def targetHomeo : Vreg Q ≃ₜ trimmed H Q.L Q.r where
  toFun x:=⟨x.val.val,x.property⟩
  invFun x:=⟨⟨x.val,actual_trim_subset_regular Q x.property⟩,x.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _

theorem source_membership (x:E₀):x∈Ereg Q↔(x:ℂ)∈sourceExterior Q:=by
  change (criticalIter d c)^[τ*p] (x:ℂ)∈trimmed H Q.L Q.r↔_
  change (criticalIter d c)^[τ*p] (x:ℂ)∈trimmed H Q.L Q.r↔(x:ℂ)∈physicalDomain
    (((criticalIter d c)^[τ*p]) ⁻¹' U) (fun j:Fin Q.q₀=>closure (Q.e j).val)
  rw [Q.he]
  rfl

/-- Actual factor-source physical exterior and the restricted regular
subtype are identified by their identical physical complex coordinate. -/
def sourceHomeo : Ereg Q ≃ₜ sourceExterior Q where
  toFun x:=⟨x.val.val,(source_membership Q x.val).1 x.property⟩
  invFun x:=⟨⟨x.val,actual_source_exterior_regular Q x.property⟩,(source_membership Q _).2 x.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _

variable {S:Type*}[TopologicalSpace S]

def upperThin (G:S→X₀):Set S:=G ⁻¹' Vreg Q
def projectionThin (G:S→X₀):upperThin Q G→trimmed H Q.L Q.r:=
  targetHomeo Q ∘ (Vreg Q).restrictPreimage G

theorem actual_thin_projection_cover (G:S→X₀)(hG:IsCoveringMap G)(hGp:IsProperMap G):
    IsCoveringMap (projectionThin Q G)∧IsProperMap (projectionThin Q G):=
  ⟨(((isCoveringMap_iff_isCoveringMapOn_univ.1 hG).mono (subset_univ (Vreg Q))).isCoveringMap_restrictPreimage).homeomorph_comp (targetHomeo Q),
    (targetHomeo Q).isProperMap.comp (hGp.restrictPreimage (Vreg Q))⟩

theorem actual_upper_factor_domain (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z):
    upperThin Q G=F ⁻¹' Ereg Q:=by
  ext z
  change G z∈Vreg Q↔π₀ (F z)∈Vreg Q
  rw [hComp]

#check actual_upper_factor_domain

def upperFactorHomeo (G:S→X₀) (F:S→E₀) (hComp:∀z,π₀ (F z)=G z) : upperThin Q G ≃ₜ (F ⁻¹' Ereg Q):=
  Homeomorph.setCongr (actual_upper_factor_domain Q G F hComp)

def factorThin (G:S→X₀) (F:S→E₀) (hComp:∀z,π₀ (F z)=G z) : upperThin Q G→sourceExterior Q:=
  sourceHomeo Q ∘ (Ereg Q).restrictPreimage F ∘ upperFactorHomeo Q G F hComp

theorem actual_thin_factor_cover (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)(hF:IsCoveringMap F)(hFp:IsProperMap F):
    IsCoveringMap (factorThin Q G F hComp)∧IsProperMap (factorThin Q G F hComp):=
  ⟨((((isCoveringMap_iff_isCoveringMapOn_univ.1 hF).mono (subset_univ (Ereg Q))).isCoveringMap_restrictPreimage).comp_homeomorph (upperFactorHomeo Q G F hComp)).homeomorph_comp (sourceHomeo Q),
    (sourceHomeo Q).isProperMap.comp ((hFp.restrictPreimage (Ereg Q)).comp (upperFactorHomeo Q G F hComp).isProperMap)⟩

/-- Literal complex factor equality on the restricted surface. -/
theorem actual_thin_factor_coordinate (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)
    (z:upperThin Q G):(factorThin Q G F hComp z).val=(F z.val).val:=rfl

theorem actual_thin_projection_coordinate (G:S→X₀) (z:upperThin Q G):
    (projectionThin Q G z).val=(G z.val).val:=rfl

/-- A genuine deck transformation of the full actual Galois
projection restricts to an actual thin-surface homeomorphism because
the physical target coordinate is literally preserved. -/
def restrictDeck (G:S→X₀) (T:S≃ₜS)(hT:∀z,G (T z)=G z):upperThin Q G≃ₜupperThin Q G :=by
  have hf:MapsTo T (upperThin Q G) (upperThin Q G):=by
    intro z hz
    change G (T z)∈Vreg Q
    rwa [hT]
  have hInv:MapsTo T.symm (upperThin Q G) (upperThin Q G):=by
    intro z hz
    change G (T.symm z)∈Vreg Q
    rw [←hT (T.symm z),T.apply_symm_apply]
    exact hz
  exact {
    toFun:=hf.restrict
    invFun:=hInv.restrict
    left_inv:=fun z=>Subtype.ext (T.symm_apply_apply z.val)
    right_inv:=fun z=>Subtype.ext (T.apply_symm_apply z.val)
    continuous_toFun:=(T.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun:=(T.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

theorem actual_deck_thin_projection (G:S→X₀) (T:S≃ₜS)(hT:∀z,G (T z)=G z)(z:upperThin Q G):
    projectionThin Q G (restrictDeck Q G T hT z)=projectionThin Q G z:=
  Subtype.ext (congrArg (fun x:X₀=>x.val) (hT z.val))
end GeneralMultibrot.ActualPrimitiveThinFactorSurface
end

section
/- Verbatim originally uncompiled ActualPrimitiveProperEndExhaustion SHA256 d31803975fd131234a02fa4b3865e82f7316357980c5740a22f2b6a2e53babb4. -/
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinSystem
namespace GeneralMultibrot.ActualPrimitiveProperEndExhaustion
set_option maxHeartbeats 2800000
set_option Elab.async false

/-- Properness and actual compact-core exhaustion force an entire
initial tail into one of the actual disjoint open regions, without
assuming any ideal endpoint convergence. -/
theorem actual_proper_path_one_low_end {Y ι:Type}[TopologicalSpace Y]
    (O:ι→Set Y)(hO:∀i,IsOpen (O i))(hSep:Pairwise (Disjoint on O))
    {K:Set Y}(hK:IsCompact K)(hCov:Kᶜ⊆⋃i,O i)
    (β:J→Y)(hp:IsProperMap β):
    ∃e:ι,∃r>0,∀t:J,(t:ℝ)<r→β t∈O e:=by
  let f:unitInterval×J→Y:=β∘Prod.snd
  have hP:IsProperMap f:=hp.comp isProperMap_snd_of_compactSpace
  obtain ⟨ε,hε,hAvoid⟩:=proper_avoids_core hP hK
  let T:Set J:={t|(t:ℝ)<ε}
  have hTc:IsPreconnected T:=by
    rw [←IsInducing.subtypeVal.isPreconnected_image]
    have he:Subtype.val '' T=Ioo 0 (min 1 ε):=by
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩;exact ⟨t.property.1,lt_min t.property.2 ht⟩
      · intro hz;exact ⟨⟨z,hz.1,hz.2.trans_le (min_le_left _ _)⟩,hz.2.trans_le (min_le_right _ _),rfl⟩
    rw [he];exact isPreconnected_Ioo
  have hIm:IsPreconnected (β '' T):=hTc.image _ hp.continuous.continuousOn
  have hSub:β '' T⊆⋃i,O i:=by
    rintro _ ⟨t,ht,rfl⟩
    exact hCov (hAvoid 0 t (Or.inl ht))
  obtain ⟨t,ht,_⟩:=choose_low_time hε one_pos
  obtain ⟨e,he⟩:=mem_iUnion.1 (hSub ⟨t,ht,rfl⟩)
  let W:=⋃i:{i:ι//i≠e},O i.val
  have hWo:IsOpen W:=isOpen_iUnion fun i=>hO i.val
  have hDis:Disjoint (O e) W:=by
    apply disjoint_left.2
    intro x hx hxW
    obtain ⟨i,hi⟩:=mem_iUnion.1 hxW
    exact disjoint_left.1 (hSep i.property.symm) hx hi
  have hUnion:β '' T⊆O e∪W:=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 (hSub hz)
    by_cases hj:i=e
    · exact Or.inl (hj ▸ hi)
    · exact Or.inr (mem_iUnion.2 ⟨⟨i,hj⟩,hi⟩)
  have hMeet:(β '' T∩O e).Nonempty:=⟨β t,mem_image_of_mem _ ht,he⟩
  exact ⟨e,ε,hε,fun v hv=>hIm.subset_left_of_subset_union (hO e) hWo hDis hUnion hMeet (mem_image_of_mem _ hv)⟩

theorem actual_proper_path_one_high_end {Y ι:Type}[TopologicalSpace Y]
    (O:ι→Set Y)(hO:∀i,IsOpen (O i))(hSep:Pairwise (Disjoint on O))
    {K:Set Y}(hK:IsCompact K)(hCov:Kᶜ⊆⋃i,O i)
    (β:J→Y)(hp:IsProperMap β):
    ∃e:ι,∃r>0,∀t:J,1-r<(t:ℝ)→β t∈O e:=by
  obtain ⟨e,r,hr,hR⟩:=actual_proper_path_one_low_end O hO hSep hK hCov (β∘revH) (hp.comp revH.isProperMap)
  refine ⟨e,r,hr,fun t ht=>?_⟩
  have hT:(rev t:ℝ)<r:=by change 1-(t:ℝ)<r;linarith
  have h:=hR (rev t) hT
  change β (rev (rev t))∈O e at h
  rwa [rev_rev] at h

variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (C:PhysicalHoles U K)(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (L:LowSystem H)
variable (β:J→physicalDomain U K)(hp:IsProperMap β)

include C H Ex L hp in
/-- Every true proper path in the prepared punctured physical plane
has actual full low-strip end approaches at both ends. -/
theorem actual_physical_proper_path_ends:
    ∃e f:Option (Fin p),
      (∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(β t:ℂ)∈P e '' S ε)∧
      ∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(β t:ℂ)∈P f '' S ε:=by
  have hCov (L:LowSystem H):(PrimitiveActualLowSystem.K H L)ᶜ⊆⋃i,O H L i:=by rw [PrimitiveActualLowSystem.K,compl_compl]
  obtain ⟨e,a,ha,hA⟩:=actual_proper_path_one_low_end (O H L) (Oopen H L) (Odisj H L) (Kcompact H L) (hCov L) β hp
  obtain ⟨f,b,hb,hB⟩:=actual_proper_path_one_high_end (O H L) (Oopen H L) (Odisj H L) (Kcompact H L) (hCov L) β hp
  refine ⟨e,f,?_,?_⟩
  · intro ε hε
    obtain ⟨L',hL'⟩:=actual_low_system_below C H Ex (fun e=>min ε (L.k e)) (fun e=>lt_min hε (L.pos e))
    obtain ⟨e',r,hr,hR⟩:=actual_proper_path_one_low_end (O H L') (Oopen H L') (Odisj H L') (Kcompact H L') (hCov L') β hp
    have hInc:∀i,O H L' i⊆O H L i:=fun i z hz=>
      (image_mono (S_mono ((hL' i).le.trans (min_le_right _ _)))) hz
    obtain ⟨t,ht,ht'⟩:=choose_low_time ha hr
    have he:e'=e:=by
      by_contra hne
      exact disjoint_left.1 (Odisj H L hne) (hInc e' (hR t ht')) (hA t ht)
    subst e'
    exact ⟨r,hr,fun t ht=>(image_mono (S_mono ((hL' e).le.trans (min_le_left _ _)))) (hR t ht)⟩
  · intro ε hε
    obtain ⟨L',hL'⟩:=actual_low_system_below C H Ex (fun e=>min ε (L.k e)) (fun e=>lt_min hε (L.pos e))
    obtain ⟨f',r,hr,hR⟩:=actual_proper_path_one_high_end (O H L') (Oopen H L') (Odisj H L') (Kcompact H L') (hCov L') β hp
    have hInc:∀i,O H L' i⊆O H L i:=fun i z hz=>
      (image_mono (S_mono ((hL' i).le.trans (min_le_right _ _)))) hz
    obtain ⟨t,ht,ht'⟩:=choose_high_time hb hr
    have he:f'=f:=by
      by_contra hne
      exact disjoint_left.1 (Odisj H L hne) (hInc f' (hR t ht')) (hB t ht)
    subst f'
    exact ⟨r,hr,fun t ht=>(image_mono (S_mono ((hL' f).le.trans (min_le_left _ _)))) (hR t ht)⟩
end GeneralMultibrot.ActualPrimitiveProperEndExhaustion
end

#check GeneralMultibrot.ActualPrimitiveThinFactorSurface.actual_thin_factor_cover
#check GeneralMultibrot.ActualPrimitiveProperEndExhaustion.actual_physical_proper_path_ends
