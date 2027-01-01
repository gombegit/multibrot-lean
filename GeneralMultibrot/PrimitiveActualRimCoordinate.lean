/- Borel coordinate on the true finite union of rim circles.
The coordinate is the literal normalized ring position, including
the forbidden mark at 0. Measurability is derived from each actual
embedded half-open circle chart. -/
module
public import GeneralMultibrot.RouteOrderG
@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped Classical
open GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.PrimitiveActualRimCoordinate
set_option maxHeartbeats 1700000
variable {X:Type}[TopologicalSpace X][PolishSpace X][MeasurableSpace X][BorelSpace X]
variable (C:GeneralMultibrot.RouteOrder.Ring X)

def circleChart : Ico (0:ℝ) 1→X := fun u=>C.c u.val
theorem chart_inj:Injective (circleChart C):=by
  intro u v he
  obtain ⟨m,hm⟩:=C.c_inj he
  have h1:(-1:ℝ)<m:=by linarith [u.property.2,v.property.1]
  have h2:(m:ℝ)<1:=by linarith [u.property.1,v.property.2]
  have h3:m=0:=by
    have :(-1:ℤ)<m:=by exact_mod_cast h1
    have :m<1:=by exact_mod_cast h2
    omega
  exact Subtype.ext (by simpa [h3] using hm.symm)

theorem chart_range:range (circleChart C)=range C.c:=by
  apply subset_antisymm
  · rintro _ ⟨u,rfl⟩;exact ⟨u.val,rfl⟩
  · rw [C.range_eq]
    rintro _ ⟨u,hu,rfl⟩
    by_cases hu1:u=1
    · refine ⟨⟨0,by norm_num,by norm_num⟩,?_⟩
      rw [hu1]
      change C.c 0 = C.c 1
      simpa only [zero_add] using (show C.c (0+1)=C.c 0 from C.per 0 0 (by norm_num)).symm
    · exact ⟨⟨u,hu.1,lt_of_le_of_ne hu.2 hu1⟩,rfl⟩

theorem chart_meas:Measurable (circleChart C):=C.c_cont.measurable.comp measurable_subtype_coe

theorem chart_embed:MeasurableEmbedding (circleChart C):=by
  letI:StandardBorelSpace (Ico (0:ℝ) 1):=measurableSet_Ico.standardBorel
  exact (chart_meas C).measurableEmbedding (chart_inj C)

def localCoord:X→ℝ:=Function.extend (circleChart C) Subtype.val (fun _=>0)

theorem local_meas:Measurable (localCoord C):=
  (chart_embed C).measurable_extend measurable_subtype_coe measurable_const

theorem local_on (u:ℝ)(hu:u∈Ico (0:ℝ) 1):localCoord C (C.c u)=u:=
  (chart_inj C).extend_apply _ _ ⟨u,hu⟩

theorem local_off {x:X}(hx:x∉range C.c):localCoord C x=0:=by
  unfold localCoord Function.extend
  have hNo:¬∃u:Ico (0:ℝ) 1,circleChart C u=x:=fun hu=>hx (chart_range C ▸ hu)
  rw [dif_neg hNo]

variable {Isl:Type}{A:Arch X Isl}(B:Rim A)
variable [Finite Isl] [∀I,Finite (B.Cir I)]
variable {Λ:Type}[MeasurableSpace Λ](Z:Sys A Λ)
include B in
theorem distinct_circle_disjoint (i j:Σ I: Isl,B.Cir I)(hne:i≠j):
    Disjoint (range (B.ring i.1 i.2).c) (range (B.ring j.1 j.2).c):=by
  apply disjoint_left.2
  rintro x ⟨s,rfl⟩ ⟨t,he⟩
  rcases i with ⟨I,κ⟩
  rcases j with ⟨J,κ'⟩
  have hIJ:I=J:=A.disj _ _ _ (B.sub I κ s) (he ▸ B.sub J κ' t)
  subst J
  have h:=B.uniq I κ κ' s t he.symm
  subst κ'
  exact hne rfl

/-- The actual starting-point evaluation suffices to prove
measurability of the source's exact coordinate; no assumption that
proper homotopy classes themselves are already measurable. -/
theorem actual_rim_coordinate_measurable
    (hSt:Measurable (fun ℓ=>Z.γ ℓ (Z.c ℓ 0))):
    Measurable (Z.coord B):=by
  letI:Fintype (Σ I: Isl,B.Cir I):=Fintype.ofFinite _
  let f:(Σ I: Isl,B.Cir I)→Λ→ℝ:=fun i ℓ=>localCoord (B.ring i.1 i.2) (Z.γ ℓ (Z.c ℓ 0))
  have hf(i:Σ I: Isl,B.Cir I):Measurable (f i):=(local_meas (B.ring i.1 i.2)).comp hSt
  have hEq:Z.coord B=fun ℓ=>∑i,f i ℓ:=by
    funext ℓ
    by_cases h:∃s∈Ico (0:ℝ) 1,∃I,∃κ:B.Cir I,Z.γ ℓ (Z.c ℓ 0)=(B.ring I κ).c s
    · obtain ⟨s,hs,I,κ,hE⟩:=h
      rw [Z.coord_eq B hs hE]
      let i:Σ I: Isl,B.Cir I:=⟨I,κ⟩
      have he:f i ℓ=s:=by
        dsimp [f,i];rw [hE];exact local_on _ _ hs
      rw [Finset.sum_eq_single i (fun j hj hne=>?_) (by simp),he]
      dsimp [f]
      apply local_off
      intro hJ
      exact disjoint_left.1 (distinct_circle_disjoint B j i hne) hJ ⟨s,hE.symm⟩
    · rw [Sys.coord,dif_neg h]
      have hz(i:Σ I: Isl,B.Cir I):f i ℓ=0:=by
        dsimp [f];apply local_off
        intro hR
        obtain ⟨u,hu⟩:Z.γ ℓ (Z.c ℓ 0)∈range (circleChart (B.ring i.1 i.2)):=(chart_range (B.ring i.1 i.2)).symm ▸ hR
        exact h ⟨u.val,u.property,i.1,i.2,hu.symm⟩
      simp [hz]
  rw [hEq]
  exact Finset.measurable_sum _ fun i _=>hf i

theorem actual_rim_start_circle_measurable
    (hSt:Measurable (Z.st))(I:Isl)(κ:B.Cir I):
    MeasurableSet {ℓ|Z.st ℓ∈range (B.ring I κ).c}:=
  (B.ring I κ).closed.measurableSet.preimage hSt

end GeneralMultibrot.PrimitiveActualRimCoordinate
