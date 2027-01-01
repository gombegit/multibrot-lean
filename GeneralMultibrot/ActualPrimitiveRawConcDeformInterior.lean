/-
Reconstructed source for actual raw-middle expansion: internal
marked stubs move inside their literal broad closed component;
first and last outer cutpoints remain fixed for the common
Conc-family. This is the true segmentwise precursor of the whole
raw Conc expansion. Source-only until central Kahn deps recheck.
-/
module
public import GeneralMultibrot.ActualPrimitiveConcPiece
@[expose] public section
noncomputable section
open Set Topology Function unitInterval
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitiveRawConcDeform
namespace GeneralMultibrot.ActualPrimitiveRawConcDeformInterior
set_option maxHeartbeats 3000000
variable {X:Type*}[TopologicalSpace X]{J J' F F':Set X}
variable (hJ:IsClosed J)(hJ':IsClosed (J'\J))
variable (hJF:Disjoint J F)(hF:F⊆F')
variable (p:Piece (S:=X))
variable (hProper:Proper F' p.a)
variable (hL:∀t∈Icc (0:I) p.l,p.a t∈J')
variable (hR:∀t∈Icc p.r (1:I),p.a t∈J')

include hJ hJ' hL in
theorem actual_internal_left_stub(h:p.raw 0∈J):
    ∀t∈Icc (0:I) p.l,p.a t∈J:=by
  have h0:p.a p.l∈J:=by simpa [Piece.raw,restrictPath] using h
  have hCon:IsPreconnected (p.a ''Icc (0:I) p.l):=isPreconnected_Icc.image _ p.a.continuous.continuousOn
  have hCov:p.a ''Icc (0:I) p.l⊆J∪(J'\J):=by
    rintro _ ⟨t,ht,rfl⟩
    by_cases hh:p.a t∈J
    · exact Or.inl hh
    · exact Or.inr ⟨hL t ht,hh⟩
  have hStay:=stay hJ hJ' disjoint_sdiff_right hCon hCov
    ⟨p.a p.l,⟨p.l,⟨p.l.property.1,le_rfl⟩,rfl⟩,h0⟩
  exact fun t ht=>hStay ⟨t,ht,rfl⟩

include hJ hJ' hR in
theorem actual_internal_right_stub(h:p.raw 1∈J):
    ∀t∈Icc p.r (1:I),p.a t∈J:=by
  have h0:p.a p.r∈J:=by simpa [Piece.raw,restrictPath] using h
  have hCon:IsPreconnected (p.a ''Icc p.r (1:I)):=isPreconnected_Icc.image _ p.a.continuous.continuousOn
  have hCov:p.a ''Icc p.r (1:I)⊆J∪(J'\J):=by
    rintro _ ⟨t,ht,rfl⟩
    by_cases hh:p.a t∈J
    · exact Or.inl hh
    · exact Or.inr ⟨hR t ht,hh⟩
  have hStay:=stay hJ hJ' disjoint_sdiff_right hCon hCov
    ⟨p.a p.r,⟨p.r,⟨le_rfl,p.r.property.2⟩,rfl⟩,h0⟩
  exact fun t ht=>hStay ⟨t,ht,rfl⟩

variable (first last:Bool)
def lower(s:I):I:=if first then p.l else lerpParam p.l 0 s
def upper(s:I):I:=if last then p.r else lerpParam p.r 1 s
lemma lower_cont:Continuous (lower p first):=by unfold lower;split_ifs <;> fun_prop
lemma upper_cont:Continuous (upper p last):=by unfold upper;split_ifs <;> fun_prop
lemma lower_le(s:I):lower p first s≤p.l:=by
  unfold lower;split_ifs
  · exact le_rfl
  · change (1-(s:ℝ))*(p.l:ℝ)+(s:ℝ)*0≤(p.l:ℝ)
    nlinarith [mul_nonneg s.property.1 p.l.property.1]
lemma upper_ge(s:I):p.r≤upper p last s:=by
  unfold upper;split_ifs
  · exact le_rfl
  · exact (lerp_mem p.r.property.2 s).1

/-- Simultaneous raw expansion, always through the literal original
compact finer path and not through an unrelated representative. -/
def expansion:C(I×I,X):=
  p.a.comp ⟨fun z:I×I=>lerpParam (lower p first z.1) (upper p last z.1) z.2,by
    have hL:Continuous (fun z:I×I=>lower p first z.1):=(lower_cont p first).comp continuous_fst
    have hU:Continuous (fun z:I×I=>upper p last z.1):=(upper_cont p last).comp continuous_fst
    apply Continuous.subtype_mk
    change Continuous (fun z:I×I=>
      (1-(z.2:ℝ))*(lower p first z.1:ℝ)+(z.2:ℝ)*(upper p last z.1:ℝ))
    fun_prop⟩
lemma expansion_zero:(expansion p first last).curry 0=p.raw:=by
  ext t
  have hLo:lower p first 0=p.l:=by unfold lower;split_ifs <;> simp
  have hUp:upper p last 0=p.r:=by unfold upper;split_ifs <;> simp
  change p.a (lerpParam (lower p first 0) (upper p last 0) t)=p.a (lerpParam p.l p.r t)
  rw [hLo,hUp]
lemma expansion_final:
    (expansion p first last).curry 1=restrictPath p.a (if first then p.l else 0) (if last then p.r else 1):=by
  ext t
  have hLo:lower p first 1=(if first then p.l else 0):=by unfold lower;split_ifs <;> simp
  have hUp:upper p last 1=(if last then p.r else 1):=by unfold upper;split_ifs <;> simp
  change p.a (lerpParam (lower p first 1) (upper p last 1) t)=_
  rw [hLo,hUp]
  rfl
include hF hProper in
lemma expansion_interior(s t:I)(ht0:t≠0)(ht1:t≠1):expansion p first last (s,t)∉F:=by
  have hLt:lower p first s<upper p last s:=(lower_le p first s).trans_lt (p.lr.trans_le (upper_ge p last s))
  have hu:=lerp_strict hLt ht0 ht1
  have hu0:0<lerpParam (lower p first s) (upper p last s) t:=by
    change (0:ℝ)<(lerpParam (lower p first s) (upper p last s) t:ℝ)
    exact (lower p first s).property.1.trans_lt hu.1
  have hu1:lerpParam (lower p first s) (upper p last s) t<1:=by
    change (lerpParam (lower p first s) (upper p last s) t:ℝ)<1
    exact (show (lerpParam (lower p first s) (upper p last s) t:ℝ)<(upper p last s:ℝ) from hu.2).trans_le (upper p last s).property.2
  exact fun he=>hProper.2.2 _ hu0.ne' hu1.ne (hF he)
include hJ hJ' hL in
lemma expansion_left_mark(s:I)(h:first=false→p.raw 0∈J):
    (expansion p first last) (s,0)∈J ∨ (first=true∧(expansion p first last) (s,0)=p.raw 0):=by
  change p.a (lerpParam (lower p first s) (upper p last s) 0)∈J∨_
  rw [lerp_zero]
  cases first with
  | false=>
    left
    exact actual_internal_left_stub hJ hJ' p hL (h rfl) _ ⟨(lower p false s).property.1,lower_le p false s⟩
  | true=>
    right
    refine ⟨rfl,?_⟩
    change p.a (lerpParam (lower p true s) (upper p last s) 0)=p.raw 0
    rw [lerp_zero]
    simp [lower,Piece.raw,restrictPath]
include hJ hJ' hR in
lemma expansion_right_mark(s:I)(h:last=false→p.raw 1∈J):
    (expansion p first last) (s,1)∈J ∨ (last=true∧(expansion p first last) (s,1)=p.raw 1):=by
  change p.a (lerpParam (lower p first s) (upper p last s) 1)∈J∨_
  rw [lerp_one]
  cases last with
  | false=>
    left
    exact actual_internal_right_stub hJ hJ' p hR (h rfl) _ ⟨upper_ge p false s,(upper p false s).property.2⟩
  | true=>
    right
    refine ⟨rfl,?_⟩
    change p.a (lerpParam (lower p first s) (upper p true s) 1)=p.raw 1
    rw [lerp_one]
    simp [upper,Piece.raw,restrictPath]
end GeneralMultibrot.ActualPrimitiveRawConcDeformInterior
