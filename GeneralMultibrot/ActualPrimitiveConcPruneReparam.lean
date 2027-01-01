/-
Actual finite concatenation regrouping support: replacing a tail by
the same trace at positive new timing transports the entire
three-piece concatenation by a real positive endpoint-fixing map.
Source-only until the pinned Conc module is rechecked.
-/
module
public import GeneralMultibrot.ActualPrimitiveConcRegroup
@[expose] public section
noncomputable section
open Set Topology Function unitInterval
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitiveConcRegroup
namespace GeneralMultibrot.ActualPrimitiveConcPruneReparam
set_option maxHeartbeats 2500000
variable {X:Type*}[TopologicalSpace X]
def PosReparam (a b:C(I,X)):Prop:=∃r:C(I,I),r 0=0∧r 1=1∧
  (∀u:I,u≠0→u≠1→(r u:ℝ)∈Ioo 0 1)∧b=a.comp r
lemma PosReparam.refl (a:C(I,X)):PosReparam a a:=by
  refine ⟨ContinuousMap.id I,rfl,rfl,?_,?_⟩
  · intro t h0 h1
    exact ⟨lt_of_le_of_ne t.property.1 (fun he=>h0 (Subtype.ext he.symm)),
      lt_of_le_of_ne t.property.2 (fun he=>h1 (Subtype.ext he))⟩
  · ext t;rfl
lemma PosReparam.trans {a b c:C(I,X)}(h:PosReparam a b)(h':PosReparam b c):PosReparam a c:=by
  obtain ⟨r,hr0,hr1,hrI,hr⟩:=h
  obtain ⟨s,hs0,hs1,hsI,hs⟩:=h'
  refine ⟨r.comp s,by change r (s 0)=0;rw [hs0,hr0],by change r (s 1)=1;rw [hs1,hr1],?_,?_⟩
  · intro t ht0 ht1
    have h:=hsI t ht0 ht1
    exact hrI (s t) (fun he=>h.1.ne' (congrArg Subtype.val he))
      (fun he=>h.2.ne (congrArg Subtype.val he))
  · rw [hs,hr]
    rfl

lemma Positive_to_ProperHom {F:Set X}{a b:C(I,X)}(hr:PosReparam a b)(hP:Proper F a):
    Hom F a b:=by
  obtain ⟨r,h0,h1,hI,h⟩:=hr
  rw [h]
  exact (proper_reparam hP r h0 h1 hI).symm

theorem third_cover(t:I):
    (∃u:I,t=firstThird u)∨(∃u:I,t=midThird u)∨(∃u:I,t=lastThird u):=by
  by_cases h:(t:ℝ)≤1/3
  · let u:I:=⟨3*(t:ℝ),by linarith [t.property.1],by linarith⟩
    exact Or.inl ⟨u,Subtype.ext (by change (t:ℝ)=3*(t:ℝ)/3;ring)⟩
  by_cases h':(t:ℝ)≤2/3
  · let u:I:=⟨3*(t:ℝ)-1,by linarith,by linarith⟩
    exact Or.inr (Or.inl ⟨u,Subtype.ext (by change (t:ℝ)=(1+(3*(t:ℝ)-1))/3;ring)⟩)
  · let u:I:=⟨3*(t:ℝ)-2,by linarith,by linarith [t.property.2]⟩
    exact Or.inr (Or.inr ⟨u,Subtype.ext (by change (t:ℝ)=(2+(3*(t:ℝ)-2))/3;ring)⟩)

def firstMap:C(I,I):=⟨firstThird,by apply Continuous.subtype_mk;fun_prop⟩
def midMap:C(I,I):=⟨midThird,by apply Continuous.subtype_mk;fun_prop⟩
def lastMap:C(I,I):=⟨lastThird,by apply Continuous.subtype_mk;fun_prop⟩

variable (a e b c:C(I,X))(h1:a 1=e 0)(h2:e 1=b 0)
theorem actual_tail_reparam(h:PosReparam b c):
    ∃h2':e 1=c 0,PosReparam (glue a e b h1 h2) (glue a e c h1 h2'):=by
  obtain ⟨r,hr0,hr1,hrI,hr⟩:=h
  have hc0:c 0=b 0:=by rw [hr];change b (r 0)=b 0;rw [hr0]
  have h2':e 1=c 0:=h2.trans hc0.symm
  let q:=glue firstMap midMap (lastMap.comp r) (by apply Subtype.ext;norm_num [firstMap,midMap,firstThird,midThird])
    (by apply Subtype.ext;change ((1+(1:ℝ))/3)=((2+(r 0:ℝ))/3);rw [hr0];norm_num)
  have hq0:q 0=0:=by
    unfold q;rw[glue_zero];apply Subtype.ext;norm_num [firstMap,firstThird]
  have hq1:q 1=1:=by
    unfold q;rw [glue_one];change lastMap (r 1)=1;rw [hr1];apply Subtype.ext;norm_num [lastMap,lastThird]
  refine ⟨h2',q,hq0,hq1,?_,?_⟩
  · intro t ht0 ht1
    rcases third_cover t with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
    · unfold q
      rw [glue_first]
      change (0:ℝ)<(u:ℝ)/3∧(u:ℝ)/3<1
      have hu:u≠0:=fun he=>ht0 (by rw [he];apply Subtype.ext;norm_num [firstThird])
      exact ⟨div_pos (lt_of_le_of_ne u.property.1 (fun he=>hu (Subtype.ext he.symm))) (by norm_num),
        by linarith [u.property.2]⟩
    · unfold q
      rw [glue_mid_exact]
      change (0:ℝ)<(1+(u:ℝ))/3∧(1+(u:ℝ))/3<1
      constructor <;> linarith [u.property.1,u.property.2]
    · unfold q
      rw [glue_last]
      change (0:ℝ)<(2+(r u:ℝ))/3∧(2+(r u:ℝ))/3<1
      have hu:u≠1:=fun he=>ht1 (by rw [he];apply Subtype.ext;norm_num [lastThird])
      have huR:(r u:ℝ)<1:=by
        by_cases he:u=0
        · rw [he,hr0];norm_num
        · exact (hrI u he hu).2
      constructor <;> linarith [(r u).property.1]
  · ext t
    rcases third_cover t with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
    · change glue a e c h1 h2' (firstThird u)=glue a e b h1 h2 (q (firstThird u))
      unfold q
      rw [glue_first,glue_first]
      change a u=glue a e b h1 h2 (firstThird u)
      rw [glue_first]
    · change glue a e c h1 h2' (midThird u)=glue a e b h1 h2 (q (midThird u))
      unfold q
      rw [glue_mid_exact,glue_mid_exact]
      change e u=glue a e b h1 h2 (midThird u)
      rw [glue_mid_exact]
    · change glue a e c h1 h2' (lastThird u)=glue a e b h1 h2 (q (lastThird u))
      unfold q
      rw [glue_last,glue_last]
      change c u=glue a e b h1 h2 (lastThird (r u))
      rw [glue_last,hr]
      rfl
end GeneralMultibrot.ActualPrimitiveConcPruneReparam
