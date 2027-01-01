/- Actual S4 finite local auxiliary metric. At most d^s
sheets per true marked endpoint and canonical class, not per
whole return. The selected auxiliary sheets are those incident
to the finite physical main-star fine palette and not the
actual primary sheets. No distant sheet count is required.
Source draft; local physical counts must be provided by the
same selected-sheet marked-end census. -/
module
public import GeneralMultibrot.ActualALSheetMetricAggregate
public import GeneralMultibrot.ActualALStarWeightCapacity
public import GeneralMultibrot.ActualALGivenSheetEndCount
public import GeneralMultibrot.ActualALRelativeLocalMarkedDegree
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal BigOperators
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualALSheetMetricAggregate
namespace GeneralMultibrot.ActualALIncidentAuxiliaryMetric
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {p m n:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}
  {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys Y N P h}
  (a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)
variable {J:Type}[Fintype J](B:SheetAtlas (X:=D.X) (J:=J))
variable (lo hi:J→Fin n)(phase:Fin n→Fin p)

/-- Local counts for the common physical trim atlas, separately
at the two true oriented endpoints. The far count is obtained
by reversing the very same sheet parameter, not duplicating it.
Consequently the auxiliary metric uses one density per sheet. -/
structure ActualEndpointCensus (dmax:ℕ):Prop where
  low:∀j,(a (B.label j)).e=some (phase (lo j))
  high:∀j,(a (B.label j)).f=some (phase (hi j))
  countLow:∀i k,(Finset.univ.filter fun j=>lo j=i∧B.label j=k).card≤dmax
  countHigh:∀i k,(Finset.univ.filter fun j=>hi j=i∧B.label j=k).card≤dmax

variable {dmax:ℕ}(C:ActualEndpointCensus a D B lo hi phase dmax)

def auxiliary (I:Finset (Fin n))(primary:Finset J):Finset J:=
  Finset.univ.filter fun j=>(lo j∈I∨hi j∈I)∧j∉primary

theorem actual_auxiliary_disjoint (I:Finset (Fin n))(primary:Finset J):
    Disjoint primary (auxiliary lo hi I primary):=by
  refine Finset.disjoint_left.2 ?_
  intro j hp h
  exact (Finset.mem_filter.1 h).2.2 hp

theorem actual_auxiliary_metric_disjoint (I:Finset (Fin n))(primary:Finset J)(z:ℂ):
    metric B primary z=0∨metric B (auxiliary lo hi I primary) z=0:=
  actual_metric_disjoint B _ _ (actual_auxiliary_disjoint lo hi I primary) z

theorem actual_label_weight_count (F:Finset J)(A:Finset (Fin m))
    (hLabel:∀j∈F,B.label j∈A)
    (hCount:∀k∈A,(F.filter fun j=>B.label j=k).card≤dmax):
    ∑j∈F,D.X (B.label j)≤(dmax:ℝ)*∑k∈A,D.X k:=by
  have he:∑j∈F,D.X (B.label j)=∑k∈A,((F.filter fun j=>B.label j=k).card:ℝ)*D.X k:=by
    calc
      _=∑j∈F,∑k∈A,if B.label j=k then D.X k else 0:=by
        apply Finset.sum_congr rfl
        intro j hj
        rw[Finset.sum_eq_single (B.label j)]
        · simp
        · intro k hk hn;simp[Ne.symm hn]
        · exact fun hn=>False.elim (hn (hLabel j hj))
      _=∑k∈A,∑j∈F,if B.label j=k then D.X k else 0:=Finset.sum_comm
      _=∑k∈A,((F.filter fun j=>B.label j=k).card:ℝ)*D.X k:=by
        apply Finset.sum_congr rfl
        intro k hk
        rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw[he,Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk=>mul_le_mul_of_nonneg_right (by exact_mod_cast hCount k hk) (D.rect.nonneg k)

include C

theorem actual_single_auxiliary_incident_weight (i:Fin n)(F:Finset J)
    (hLo:∀j∈F,lo j=i∨hi j=i)
    (hInc:∀e,∑k,incid a k e*D.X k≤1/h e):
    ∑j∈F,D.X (B.label j)≤(dmax:ℝ)*(1/h (some (phase i))):=by
  let A₀:Finset (Fin m):=Finset.univ.filter fun k=>(a k).e=some (phase i)
  let A₁:Finset (Fin m):=Finset.univ.filter fun k=>(a k).f=some (phase i)
  let F₀:=F.filter fun j=>lo j=i
  let F₁:=F.filter fun j=>hi j=i
  have h0:∀j∈F₀,B.label j∈A₀:=fun j hj=>Finset.mem_filter.2
    ⟨Finset.mem_univ _,by rw[C.low j,(Finset.mem_filter.1 hj).2]⟩
  have h1:∀j∈F₁,B.label j∈A₁:=fun j hj=>Finset.mem_filter.2
    ⟨Finset.mem_univ _,by rw[C.high j,(Finset.mem_filter.1 hj).2]⟩
  have hc₀:∀k∈A₀,(F₀.filter fun j=>B.label j=k).card≤dmax:=by
    intro k hk
    refine (Finset.card_le_card ?_).trans (C.countLow i k)
    intro j hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,(Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2,(Finset.mem_filter.1 hj).2⟩
  have hc₁:∀k∈A₁,(F₁.filter fun j=>B.label j=k).card≤dmax:=by
    intro k hk
    refine (Finset.card_le_card ?_).trans (C.countHigh i k)
    intro j hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,(Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2,(Finset.mem_filter.1 hj).2⟩
  have hW₀:=actual_label_weight_count a D B F₀ A₀ h0 hc₀
  have hW₁:=actual_label_weight_count a D B F₁ A₁ h1 hc₁
  have hF:F⊆F₀∪F₁:=by
    intro j hj
    rcases hLo j hj with he|he
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨hj,he⟩))
    · exact Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨hj,he⟩))
  have hF':∑j∈F,D.X (B.label j)≤∑j∈F₀,D.X (B.label j)+∑j∈F₁,D.X (B.label j):=by
    calc
      _≤∑j∈F,((if lo j=i then D.X (B.label j) else 0)+(if hi j=i then D.X (B.label j) else 0)):=by
        apply Finset.sum_le_sum
        intro j hj
        rcases hLo j hj with hL|hR
        · simp[hL];split_ifs <;> linarith[D.rect.nonneg (B.label j)]
        · simp[hR];split_ifs <;> linarith[D.rect.nonneg (B.label j)]
      _=∑j∈F₀,D.X (B.label j)+∑j∈F₁,D.X (B.label j):=by
        unfold F₀ F₁
        rw[Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter]
  have hA:∑k∈A₀,D.X k+∑k∈A₁,D.X k=∑k,incid a k (some (phase i))*D.X k:=by
    unfold A₀ A₁
    rw[Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold incid
    split_ifs <;> ring
  calc
    _≤_:=hF'
    _≤(dmax:ℝ)*(∑k∈A₀,D.X k)+(dmax:ℝ)*(∑k∈A₁,D.X k):=add_le_add hW₀ hW₁
    _=(dmax:ℝ)*(∑k,incid a k (some (phase i))*D.X k):=by rw[←mul_add,hA]
    _≤_:=mul_le_mul_of_nonneg_left (hInc _) (by positivity)

/-- Only the finite incident physical palette contributes: every
auxiliary sheet touches some i∈I. The two true endpoint counts
and the canonical incidence budget give exactly one total
per-flower capacity factor (or a safe finite factor of two if
orientation is duplicated in a later adapter). -/
theorem actual_auxiliary_area (I:Finset (Fin n))(primary:Finset J)
    {K:ℝ}(hK:0≤K)(hScale:∀i∈I,1/h (some (phase i))≤2*K)
    (hInc:∀e,∑k,incid a k e*D.X k≤1/h e):
    ∫⁻z,(metric B (auxiliary lo hi I primary) z)^2≤
      ENNReal.ofReal (2*(I.card:ℝ)*(dmax:ℝ)*K):=by
  let F:=auxiliary lo hi I primary
  let F_i:=fun i=>F.filter fun j=>lo j=i∨hi j=i
  have hWeight:∑j∈F,D.X (B.label j)≤∑i∈I,∑j∈F_i i,D.X (B.label j):=by
    calc
      _≤∑j∈F,∑i∈I,if lo j=i∨hi j=i then D.X (B.label j) else 0:=by
        apply Finset.sum_le_sum
        intro j hj
        obtain ho|ho:lo j∈I∨hi j∈I:=(Finset.mem_filter.1 hj).2.1
        · have h:=Finset.single_le_sum (f:=fun i=>if lo j=i∨hi j=i then D.X (B.label j) else 0)
            (fun i _=>by split_ifs <;> simp[D.rect.nonneg]) ho
          simpa using h
        · have h:=Finset.single_le_sum (f:=fun i=>if lo j=i∨hi j=i then D.X (B.label j) else 0)
            (fun i _=>by split_ifs <;> simp[D.rect.nonneg]) ho
          simpa using h
      _=∑i∈I,∑j∈F,if lo j=i∨hi j=i then D.X (B.label j) else 0:=Finset.sum_comm
      _=∑i∈I,∑j∈F_i i,D.X (B.label j):=by
        apply Finset.sum_congr rfl
        intro i _
        rw[Finset.sum_filter]
  have hArea:∑i∈I,∑j∈F_i i,D.X (B.label j)≤2*(I.card:ℝ)*(dmax:ℝ)*K:=by
    calc
      _≤∑i∈I,(dmax:ℝ)*(2*K):=Finset.sum_le_sum fun i hIi=>
        (actual_single_auxiliary_incident_weight a D B lo hi phase C i (F_i i)
          (fun j hj=>(Finset.mem_filter.1 hj).2) hInc).trans
            (mul_le_mul_of_nonneg_left (hScale i hIi) (by positivity))
      _=2*(I.card:ℝ)*(dmax:ℝ)*K:=by rw[Finset.sum_const,nsmul_eq_mul];ring
  rw[actual_metric_area B,←ENNReal.ofReal_sum_of_nonneg (fun j _=>D.rect.nonneg (B.label j))]
  exact ENNReal.ofReal_le_ofReal (hWeight.trans hArea)

/-- In the actual chosen wide star W≥K/(16d), local relative
depth s≤S₀, and ≤b incident fine holes. The multiplicative
auxiliary cost depends on d,b,S₀ only, BEFORE the lag length. -/
theorem actual_auxiliary_uniform_area (I:Finset (Fin n))(primary:Finset J)
    {d b S₀:ℕ}(hd:2≤d)(hCard:I.card≤b)(hDegree:dmax≤d^S₀)
    {K W:ℝ}(hK:0<K)(hW:K/(16*(d:ℝ))≤W)
    (hScale:∀i∈I,1/h (some (phase i))≤2*K)
    (hInc:∀e,∑k,incid a k e*D.X k≤1/h e):
    ∫⁻z,(metric B (auxiliary lo hi I primary) z)^2≤
      ENNReal.ofReal ((32*(d:ℝ)*(b:ℝ)*(d:ℝ)^S₀)*W):=by
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hbR:(I.card:ℝ)≤(b:ℝ):=by exact_mod_cast hCard
  have heR:(dmax:ℝ)≤(d:ℝ)^S₀:=by exact_mod_cast hDegree
  have hWr:K≤16*(d:ℝ)*W:=by
    simpa[mul_comm] using (div_le_iff₀ (by positivity :0<16*(d:ℝ))).1 hW
  refine (actual_auxiliary_area a D B lo hi phase C I primary hK.le hScale hInc).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤2*(b:ℝ)*(d:ℝ)^S₀*K:=by gcongr
    _≤2*(b:ℝ)*(d:ℝ)^S₀*(16*(d:ℝ)*W):=mul_le_mul_of_nonneg_left hWr (by positivity)
    _=_:=by ring

end GeneralMultibrot.ActualALIncidentAuxiliaryMetric
