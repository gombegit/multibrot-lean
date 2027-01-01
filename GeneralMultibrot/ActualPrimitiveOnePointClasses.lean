/- Exact compact proper homotopy transport between a finite physical
plane and its one-point compactification. Strictly independent of a
particular marked center model. The reflecting direction never allows
the actual endpoint tracks to cross the isolated infinity hole. -/
module
public import GeneralMultibrot.PrimitiveKahnSourcePaths
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Function Topology Filter
open GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveOnePointClasses
abbrev Sph:=OnePoint ℂ
def inc:C(ℂ,Sph):=⟨(↑),OnePoint.continuous_coe⟩
def holes(D:Set ℂ):Set Sph:=inc ''D∪{OnePoint.infty}
theorem mem_holes {D:Set ℂ}{z:ℂ}:inc z∈holes D↔z∈D:=by
  constructor
  · rintro (⟨x,hx,he⟩|he)
    · exact (OnePoint.coe_injective he) ▸ hx
    · exact (OnePoint.coe_ne_infty z he).elim
  · intro hz;exact Or.inl (mem_image_of_mem inc hz)
def dn(x:Sph):ℂ:=x.elim 0 id
theorem coe_dn{x:Sph}(h:x≠OnePoint.infty):((dn x:ℂ):Sph)=x:=by
  induction x using OnePoint.rec with
  | infty=>exact (h rfl).elim
  | coe z=>rfl
theorem dn_cont:ContinuousOn dn ({OnePoint.infty}:Set Sph)ᶜ:=by
  intro x hx
  induction x using OnePoint.rec with
  | infty=>exact (hx rfl).elim
  | coe z=>
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt,OnePoint.nhds_coe_eq,tendsto_map'_iff]
    exact tendsto_id

theorem hom_plane_to_sphere {D:Set ℂ}{a b:C(unitInterval,ℂ)}(h:Hom D a b):
    Hom (holes D) (inc.comp a) (inc.comp b):=by
  apply Hom.map inc
  have he:inc ⁻¹'holes D=D:=by ext z;exact mem_holes
  rw[he];exact h

theorem hom_sphere_to_plane {D:Set ℂ}(hD:IsCompact D){a b:C(unitInterval,ℂ)}
    (h:Hom (holes D) (inc.comp a) (inc.comp b)):Hom D a b:=by
  obtain ⟨H,h0,h1,hP⟩:=hom_iff.1 h
  have hDis:Disjoint (inc ''D) ({OnePoint.infty}:Set Sph):=by
    apply disjoint_left.2
    rintro x ⟨z,hz,rfl⟩ he
    exact OnePoint.coe_ne_infty z he
  have hTrack(t:unitInterval)(ht:t=0∨t=1):∀s,H (s,t)∈inc ''D:=by
    let K:C(unitInterval,Sph):=⟨fun s=>H (s,t),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hSub:range K⊆inc ''D∪{OnePoint.infty}:=by
      rintro _ ⟨s,rfl⟩
      rcases ht with rfl|rfl
      · exact (hP s).1
      · exact (hP s).2.1
    have hFirst:K 0∈inc ''D:=by
      change H (0,t)∈inc ''D
      rw [h0]
      have ht':H (0,t)∈holes D:=hSub (mem_range_self 0)
      rw[h0] at ht'
      exact mem_image_of_mem inc (mem_holes.1 ht')
    exact fun s=>stay (hD.image inc.continuous).isClosed isClosed_singleton hDis
      (isPreconnected_range K.continuous) hSub ⟨K 0,mem_range_self 0,hFirst⟩ (mem_range_self s)
  have hFinite(q:unitInterval×unitInterval):H q≠OnePoint.infty:=by
    intro he
    by_cases hq0:q.2=0
    · exact disjoint_left.1 hDis (hTrack q.2 (Or.inl hq0) q.1) he
    by_cases hq1:q.2=1
    · exact disjoint_left.1 hDis (hTrack q.2 (Or.inr hq1) q.1) he
    exact (hP q.1).2.2 q.2 hq0 hq1 (Or.inr he)
  let G:C(unitInterval×unitInterval,ℂ):=⟨fun q=>dn (H q),dn_cont.comp_continuous H.continuous hFinite⟩
  have hG (q:unitInterval×unitInterval):inc (G q)=H q:=coe_dn (hFinite q)
  refine hom_iff.2 ⟨G,fun t=>OnePoint.coe_injective ((hG (0,t)).trans (h0 t)),
    fun t=>OnePoint.coe_injective ((hG (1,t)).trans (h1 t)),fun s=>?_⟩
  refine ⟨mem_holes.1 ?_,mem_holes.1 ?_,fun t ht0 ht1 he=>(hP s).2.2 t ht0 ht1 ?_⟩
  · change inc (G (s,0))∈holes D
    rw [hG];exact (hP s).1
  · change inc (G (s,1))∈holes D
    rw [hG];exact (hP s).2.1
  · change H (s,t)∈holes D
    rw [←hG];exact mem_holes.2 he

theorem homU_sphere_to_plane {D:Set ℂ}(hD:IsCompact D){a b:C(unitInterval,ℂ)}
    (h:HomU (holes D) (inc.comp a) (inc.comp b)):HomU D a b:=by
  rcases h with h|h
  · exact Or.inl (hom_sphere_to_plane hD h)
  · have he:revp (inc.comp b)=inc.comp (revp b):=rfl
    rw[he] at h;exact Or.inr (hom_sphere_to_plane hD h)
end GeneralMultibrot.ActualPrimitiveOnePointClasses
#print axioms GeneralMultibrot.ActualPrimitiveOnePointClasses.hom_plane_to_sphere
#print axioms GeneralMultibrot.ActualPrimitiveOnePointClasses.homU_sphere_to_plane
