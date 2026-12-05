import PEqualNP.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
namespace PEqualNP.Outside.L_clb_442.BooleanCubeMoments
open Finset
open scoped BigOperators

theorem even_binomial_le (m j : ℕ) (hj : j ≤ m) :
    ((2*m).choose (2*j) : ℝ) ≤ (m.choose j : ℝ)*(2*(m:ℝ))^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have below : j < m := by omega
    have old := ih below.le
    have step (n k : ℕ) (hk : k ≤ n) :
        (n.choose (k+1):ℝ)*((k:ℝ)+1)=(n.choose k:ℝ)*((n:ℝ)-k) := by
      have h : (n.choose (k+1):ℝ)*((k:ℝ)+1)=(n.choose k:ℝ)*((n-k:ℕ):ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq n k
      simpa [Nat.cast_sub hk] using h
    have s₀ := step (2*m) (2*j) (by omega)
    have s₁ := step (2*m) (2*j+1) (by omega)
    have sm := step m j below.le
    push_cast at s₀ s₁
    have diff : 0 ≤ (m:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast below.le)
    have oddBound : 2*((m:ℝ)-j)-1 ≤ (2*m)*(2*(j:ℝ)+1) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ)) (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
    have w : 0 ≤ 2*((m:ℝ)-j)*(2*((m:ℝ)-j)-1) := by
      have h : (j:ℝ)+1 ≤ m := by exact_mod_cast below
      exact mul_nonneg (by linarith) (by linarith)
    have lhs :
        ((2*m).choose (2*j+1+1):ℝ)*((2*(j:ℝ)+2)*(2*j+1)) =
        ((2*m).choose (2*j):ℝ)*(2*((m:ℝ)-j)*(2*((m:ℝ)-j)-1)) := by
      linear_combination (2*(j:ℝ)+1)*s₁+(2*(m:ℝ)-2*j-1)*s₀
    have upper := mul_le_mul_of_nonneg_right old w
    have factor := mul_le_mul_of_nonneg_left oddBound
      (show 0 ≤ (m.choose j:ℝ)*(2*(m:ℝ))^j*(2*((m:ℝ)-j)) by positivity)
    rw [show 2*(j+1)=2*j+1+1 by omega,pow_succ]
    apply (mul_le_mul_iff_left₀ (show 0 < (2*(j:ℝ)+2)*(2*j+1) by positivity)).mp
    rw [lhs]
    calc
      _ ≤ _ := upper
      _ ≤ ((m.choose j:ℝ)*(2*(m:ℝ))^j*(2*((m:ℝ)-j)))*((2*m)*(2*(j:ℝ)+1)) := by
        convert factor using 1 <;> ring
      _ = _ := by linear_combination -((2*(m:ℝ))^j*(2*m)*2*(2*(j:ℝ)+1))*sm

theorem parity_sum (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (2*m+1), f k =
      (∑ j ∈ Finset.range (m+1), f (2*j)) + ∑ j ∈ Finset.range m, f (2*j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ (fun j => f (2*j)) (m+1),Finset.sum_range_succ (fun j => f (2*j+1)) m]
    rw [show 2*(m+1)=2*m+1+1 by omega]
    ring

theorem symmetric_even (a b : ℝ) (m : ℕ) :
    ((a+b)^(2*m)+(a-b)^(2*m))/2 ≤ (a^2+(2*(m:ℝ))*b^2)^m := by
  let term := fun k : ℕ => (b^k+(-b)^k)/2 * a^(2*m-k)*((2*m).choose k : ℝ)
  have expansion : ((a+b)^(2*m)+(a-b)^(2*m))/2 = ∑ k ∈ Finset.range (2*m+1), term k := by
    rw [add_comm a b,sub_eq_add_neg,add_comm a (-b),add_pow b a,add_pow (-b) a,← Finset.sum_add_distrib,
        Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [term]
    ring
  have odd (j : ℕ) : term (2*j+1)=0 := by
    simp [term,pow_succ _ (2*j),pow_mul,neg_sq]
  have even (j : ℕ) : term (2*j) = (b^2)^j*(a^2)^(m-j)*((2*m).choose (2*j):ℝ) := by
    simp only [term,← Nat.mul_sub,pow_mul,neg_sq]
    ring
  rw [expansion,parity_sum,show (∑ j ∈ Finset.range m, term (2*j+1))=0 by simp [odd],add_zero]
  rw [add_comm (a^2),add_pow]
  apply Finset.sum_le_sum
  intro j hj
  rw [even,mul_pow]
  have h := mul_le_mul_of_nonneg_left (even_binomial_le m j (by have := Finset.mem_range.mp hj; omega))
       (show 0 ≤ (b^2)^j*(a^2)^(m-j) by positivity)
  convert h using 1 <;> ring

theorem bernoulli_even (p a b : ℝ) (hp : 0≤p) (hp' : p≤1) (m : ℕ) :
    (1-p)*(a-p*b)^(2*m) + p*(a+(1-p)*b)^(2*m) ≤ (a^2+(2*(m:ℝ))*b^2)^m := by
  have segment (y : ℝ) (hy : -1≤y) (hy' : y≤1) :
      (a+y*b)^(2*m) ≤ (1+y)/2*(a+b)^(2*m)+(1-y)/2*(a-b)^(2*m) := by
    have cv : ConvexOn ℝ Set.univ (fun x : ℝ => x^(2*m)) :=
      (show Even (2*m) from ⟨m,by omega⟩).convexOn_pow
    have h := cv.2 (Set.mem_univ (a+b)) (Set.mem_univ (a-b))
      (show 0 ≤ (1+y)/2 by linarith) (show 0 ≤ (1-y)/2 by linarith)
      (show (1+y)/2+(1-y)/2=1 by ring)
    simp only [smul_eq_mul] at h
    convert h using 1 <;> ring
  have first := mul_le_mul_of_nonneg_left (segment (-p) (by linarith) (by linarith)) (sub_nonneg.mpr hp')
  have second := mul_le_mul_of_nonneg_left (segment (1-p) (by linarith) (by linarith)) hp
  apply le_trans _ (symmetric_even a b m)
  calc
    _ = (1-p)*(a+(-p)*b)^(2*m)+p*(a+(1-p)*b)^(2*m) := by ring
    _ ≤ _ := add_le_add first second
    _ = _ := by ring

end PEqualNP.Outside.L_clb_442.BooleanCubeMoments

namespace PEqualNP.Outside.L_clb_442.BooleanCubeMoments
open Finset
open scoped BigOperators

theorem finite_minkowski {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (m : ℕ) (hm : 0 < m) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : ∑ i ∈ s, w i*(f i)^m ≤ a^m) (hgb : ∑ i ∈ s, w i*(g i)^m ≤ b^m) :
    ∑ i ∈ s, w i*(f i+g i)^m ≤ (a+b)^m := by
  let z (i : ι) := (w i)^((m:ℝ)⁻¹)
  have hz (i) (hi : i∈s) : 0 ≤ z i := Real.rpow_nonneg (hw i hi) _
  have scaled (h : ι → ℝ) : ∑ i ∈ s, (z i*h i)^(m:ℝ) = ∑ i ∈ s, w i*(h i)^m := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.rpow_natCast,mul_pow,show (z i)^m=w i from Real.rpow_inv_natCast_pow (hw i hi) hm.ne']
  have h := Real.Lp_add_le_of_nonneg s (f := fun i => z i*f i) (g := fun i => z i*g i)
    (show (1:ℝ) ≤ m by exact_mod_cast hm) (fun i hi => mul_nonneg (hz i hi) (hf i hi))
    (fun i hi => mul_nonneg (hz i hi) (hg i hi))
  simp_rw [← mul_add] at h
  rw [scaled,scaled,scaled] at h
  simp only [one_div] at h
  have root (v : ι → ℝ) (hv : ∀ i ∈ s, 0 ≤ v i) (u : ℝ) (hu : 0 ≤ u)
      (bound : ∑ i ∈ s, w i * (v i)^m ≤ u^m) :
      (∑ i ∈ s, w i * (v i)^m)^((m:ℝ)⁻¹) ≤ u := by
    rw [← Real.pow_rpow_inv_natCast hu hm.ne']
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hv i hi) _))
      bound (by positivity)
  have bound := h.trans (add_le_add (root f hf a ha hfa) (root g hg b hb hgb))
  have pos : 0 ≤ ∑ i ∈ s, w i*(f i+g i)^m :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (add_nonneg (hf i hi) (hg i hi)) _)
  have final := pow_le_pow_left₀ (Real.rpow_nonneg pos ((m:ℝ)⁻¹)) bound m
  rwa [Real.rpow_inv_natCast_pow pos hm.ne'] at final

section Cube
variable {α : Type*} [DecidableEq α]

noncomputable def sampleWeight (p : ℝ) (D S : Finset α) := p^S.card * (1-p)^(D.card-S.card)
noncomputable def centered (p : ℝ) (S : Finset α) (u : α) : ℝ := (if u∈S then 1 else 0)-p
noncomputable def evalPoly (p : ℝ) (D : Finset α) (c : Finset α → ℝ) (S : Finset α) :=
  ∑ A ∈ D.powerset, c A * ∏ u ∈ A, centered p S u
noncomputable def energy (q : ℝ) (D : Finset α) (c : Finset α → ℝ) :=
  ∑ A ∈ D.powerset, q^A.card*(c A)^2
noncomputable def cubeMoment (p : ℝ) (D : Finset α) (c : Finset α → ℝ) (m : ℕ) :=
  ∑ S ∈ D.powerset, sampleWeight p D S * (evalPoly p D c S)^(2*m)

theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (D S : Finset α) :
    0 ≤ sampleWeight p D S :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hq) _)

theorem eval_outside (p : ℝ) (D : Finset α) (c : Finset α → ℝ) (S : Finset α) (u : α) (hu : u∉D) :
    evalPoly p D c (insert u S) = evalPoly p D c S := by
  apply Finset.sum_congr rfl
  intro A hA
  apply congrArg (c A * ·)
  apply Finset.prod_congr rfl
  intro j hj
  have ne : j≠u := fun eq => hu (eq ▸ Finset.mem_powerset.mp hA hj)
  simp [centered,ne]

theorem eval_split (p : ℝ) (D : Finset α) (c : Finset α → ℝ) (S : Finset α) (u : α) (hu : u∉D) :
    evalPoly p (insert u D) c S = evalPoly p D c S +
      centered p S u * evalPoly p D (fun A => c (insert u A)) S := by
  unfold evalPoly
  rw [Finset.sum_powerset_insert hu,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  have na : u∉A := fun h => hu (Finset.mem_powerset.mp hA h)
  rw [Finset.prod_insert na]
  ring

theorem energy_split (q : ℝ) (D : Finset α) (c : Finset α → ℝ) (u : α) (hu : u∉D) :
    energy q (insert u D) c = energy q D c + q*energy q D (fun A => c (insert u A)) := by
  unfold energy
  rw [Finset.sum_powerset_insert hu,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  have na : u∉A := fun h => hu (Finset.mem_powerset.mp hA h)
  rw [Finset.card_insert_of_notMem na,pow_succ]
  ring

theorem moment_split (p : ℝ) (D : Finset α) (c : Finset α → ℝ) (u : α) (hu : u∉D) (m : ℕ) :
    cubeMoment p (insert u D) c m =
    ∑ S ∈ D.powerset, sampleWeight p D S *
      ((1-p)*(evalPoly p D c S-p*evalPoly p D (fun A => c (insert u A)) S)^(2*m)
       +p*(evalPoly p D c S+(1-p)*evalPoly p D (fun A => c (insert u A)) S)^(2*m)) := by
  unfold cubeMoment
  rw [Finset.sum_powerset_insert hu,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have sub := Finset.mem_powerset.mp hS
  have sn : u ∉ S := fun h => hu (sub h)
  have card := Finset.card_le_card sub
  simp only [eval_split p D c _ u hu,eval_outside p D _ S u hu,centered,if_neg sn,zero_sub,
    Finset.mem_insert_self,ite_true,sampleWeight,Finset.card_insert_of_notMem hu,
    Finset.card_insert_of_notMem sn,Nat.add_sub_add_right,
    show D.card+1-S.card=(D.card-S.card)+1 by omega,pow_succ p S.card,pow_succ (1-p) (D.card-S.card)]
  ring

theorem product_even_bound (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (D : Finset α) (m : ℕ) (hm : 0 < m) :
    ∀ c : Finset α → ℝ, cubeMoment p D c m ≤ (energy (2*(m:ℝ)) D c)^m := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    intro c
    simp [cubeMoment,evalPoly,energy,sampleWeight,pow_mul]
  | @insert u D hu ih =>
    intro c
    let d := fun A => c (insert u A)
    let q : ℝ := 2*m
    have qpos : 0 ≤ q := by dsimp [q]; positivity
    have energies (e : Finset α → ℝ) : 0 ≤ energy q D e :=
      Finset.sum_nonneg fun A _ => mul_nonneg (pow_nonneg qpos _) (sq_nonneg _)
    rw [moment_split p D c u hu m,energy_split _ D c u hu]
    apply le_trans (Finset.sum_le_sum (g := fun S => sampleWeight p D S *
        ((evalPoly p D c S)^2+q*(evalPoly p D d S)^2)^m) ?_)
    · refine finite_minkowski D.powerset (sampleWeight p D) (fun S => (evalPoly p D c S)^2)
        (fun S => q*(evalPoly p D d S)^2) (fun S _ => weight_nonneg hp hq D S)
        (fun _ _ => sq_nonneg _) (fun S _ => mul_nonneg qpos (sq_nonneg _)) m hm
        (energy q D c) (q*energy q D d) (energies c) (mul_nonneg qpos (energies d)) ?_ ?_
      · simpa only [cubeMoment,pow_mul] using ih c
      · have scale := mul_le_mul_of_nonneg_left (ih d) (pow_nonneg qpos m)
        simpa only [cubeMoment,pow_mul,mul_pow,Finset.mul_sum,mul_left_comm,mul_assoc,q] using scale
    · intro S _
      exact mul_le_mul_of_nonneg_left (bernoulli_even p _ _ hp hq m) (weight_nonneg hp hq D S)

end Cube
end PEqualNP.Outside.L_clb_442.BooleanCubeMoments

namespace PEqualNP.Outside.L_clb_442.TriangleIncidence
open Finset
open scoped BigOperators

abbrev Vertices (v : ℕ) := Finset (Fin v)
abbrev Graph (v : ℕ) := Finset (Vertices v)
def triples (v : ℕ) := (Finset.univ : Vertices v).powersetCard 3
def pairs (v : ℕ) := (Finset.univ : Vertices v).powersetCard 2
def star {v : ℕ} (e : Vertices v) := (triples v).filter (e ⊆ ·)
def damaged {v : ℕ} (F : Graph v) (e : Vertices v) :=
  (star e).filter (fun τ => ∃ f ∈ F, f ⊆ τ)

theorem third {v : ℕ} {e τ : Vertices v} (he : e.card = 2) (ht : τ.card = 3) (sub : e ⊆ τ) :
    ∃ x, x ∉ e ∧ τ = insert x e := by
  have hc : (τ \ e).card = 1 := by rw [Finset.card_sdiff_of_subset sub,he,ht]
  obtain ⟨x,eq⟩ := Finset.card_eq_one.mp hc
  have hm : x ∈ τ \ e := eq ▸ Finset.mem_singleton_self _
  refine ⟨x,(Finset.mem_sdiff.mp hm).2,?_⟩
  rw [← Finset.sdiff_union_of_subset sub,eq,Finset.singleton_union]

theorem other_pair {v : ℕ} {e f : Vertices v} {x : Fin v} (he : e.card=2) (hf : f.card=2)
    (ne : f≠e) (inside : f ⊆ insert x e) : x∈f ∧ ∃ y∈e, y∈f := by
  constructor
  · by_contra hx
    have sub : f ⊆ e := fun y hy => (Finset.mem_insert.mp (inside hy)).resolve_left (fun eq => hx (eq ▸ hy))
    exact ne (Finset.eq_of_subset_of_card_le sub (by omega))
  · by_contra! no
    have sub : f ⊆ {x} := by
      intro y hy
      exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp (inside hy)).resolve_right (fun ey => no y ey hy))
    have h := Finset.card_le_card sub
    simp [hf] at h

theorem star_card {v : ℕ} {e : Vertices v} (he : e.card=2) : (star e).card=v-2 := by
  unfold star triples
  rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (by omega),he]
  simp

theorem damaged_limit {v : ℕ} (F : Graph v) (U e : Vertices v)
    (forced : ∀ f ∈ F, f.card=2 ∧ f ⊆ U) (he : e.card=2) (free : e∉F) :
    (damaged F e).card ≤ U.card ∧ ((damaged F e).Nonempty → ∃ y∈e, y∈U) := by
  have site (τ) (hτ : τ ∈ damaged F e) :
      τ ∈ U.image (fun x => insert x e) ∧ ∃ y∈e, y∈U := by
    obtain ⟨st,f,hF,hsub⟩ := Finset.mem_filter.mp hτ
    obtain ⟨tri,contained⟩ := Finset.mem_filter.mp st
    have hτcard := (Finset.mem_powersetCard.mp tri).2
    obtain ⟨x,_,eq⟩ := third he hτcard contained
    obtain ⟨xf,y,ye,yf⟩ := other_pair he (forced f hF).1 (fun eq => free (eq ▸ hF)) (eq ▸ hsub)
    exact ⟨Finset.mem_image.mpr ⟨x,(forced f hF).2 xf,eq.symm⟩,y,ye,(forced f hF).2 yf⟩
  have subset : damaged F e ⊆ U.image (fun x => insert x e) := fun τ h => (site τ h).1
  exact ⟨(Finset.card_le_card subset).trans Finset.card_image_le,
    fun ⟨τ,hτ⟩ => (site τ hτ).2⟩

theorem pair_determines_triple {v : ℕ} {e f τ υ : Vertices v}
    (he : e.card=2) (hf : f.card=2) (ne : f≠e) (ht : τ.card=3) (hu : υ.card=3)
    (et : e ⊆ τ) (ft : f ⊆ τ) (eu : e ⊆ υ) (fu : f ⊆ υ) : τ=υ := by
  obtain ⟨x,_,tx⟩ := third he ht et
  obtain ⟨y,ny,uy⟩ := third he hu eu
  have fx := (other_pair he hf ne (tx ▸ ft)).1
  have fy := (other_pair he hf ne (uy ▸ fu)).1
  have xy : y=x := (Finset.mem_insert.mp (show y ∈ insert x e from tx ▸ ft fy)).resolve_right ny
  rw [tx,uy,xy]

theorem marked_edge_count {v : ℕ} (U : Vertices v) :
    ((pairs v).filter (fun e => ∃ x∈e,x∈U)).card ≤ U.card*v := by
  let near := fun x : Fin v => (pairs v).filter ({x} ⊆ ·)
  have sub : ((pairs v).filter (fun e => ∃ x∈e,x∈U)) ⊆ U.biUnion near := by
    intro e he
    obtain ⟨edge,x,xe,xU⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨x,xU,Finset.mem_filter.mpr ⟨edge,Finset.singleton_subset_iff.mpr xe⟩⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le_card_mul
  intro x _
  unfold near pairs
  rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (by simp)]
  simp

end PEqualNP.Outside.L_clb_442.TriangleIncidence

namespace PEqualNP.Outside.L_clb_442.TriangleIncidence
open Finset
open scoped BigOperators

def freeEdges {v : ℕ} (F : Graph v) (τ : Vertices v) := τ.powersetCard 2 \ F
noncomputable def contribution {v : ℕ} (F : Graph v) (p : ℝ) (τ : Vertices v) (A : Graph v) : ℝ :=
  if A ⊆ freeEdges F τ then p^((freeEdges F τ).card-A.card) else 0
noncomputable def coefficient {v : ℕ} (F : Graph v) (p : ℝ) (A : Graph v) :=
  ∑ τ ∈ triples v, contribution F p τ A
noncomputable def linearError {v : ℕ} (F : Graph v) (p : ℝ) (e : Vertices v) :=
  coefficient F p {e} - ((v-2 : ℕ) : ℝ)*p^2

theorem free_card {v : ℕ} (F : Graph v) {τ : Vertices v} (ht : τ∈triples v) :
    (freeEdges F τ).card ≤ 3 := by
  have sub := Finset.card_le_card (show freeEdges F τ ⊆ τ.powersetCard 2 from Finset.sdiff_subset)
  have sz := (Finset.mem_powersetCard.mp ht).2
  simpa [Finset.card_powersetCard,sz] using sub

theorem contribution_range {v : ℕ} (F : Graph v) (τ : Vertices v) (A : Graph v) {p : ℝ}
    (hp : 0≤p) (hq : p≤1) : 0 ≤ contribution F p τ A ∧ contribution F p τ A ≤ 1 := by
  unfold contribution
  split <;> simp_all [pow_nonneg,pow_le_one₀]

theorem unique_triangle {v : ℕ} {F A : Graph v} (sz : 2 ≤ A.card) {τ υ : Vertices v}
    (ht : τ∈triples v) (hu : υ∈triples v) (ta : A ⊆ freeEdges F τ) (ua : A ⊆ freeEdges F υ) : τ=υ := by
  obtain ⟨e,he,f,hf,ne⟩ := Finset.one_lt_card.mp sz
  have et := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (ta he)).1
  have ft := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (ta hf)).1
  have eu := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (ua he)).1
  have fu := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (ua hf)).1
  exact pair_determines_triple et.2 ft.2 ne.symm (Finset.mem_powersetCard.mp ht).2
    (Finset.mem_powersetCard.mp hu).2 et.1 ft.1 eu.1 fu.1

theorem large_coefficient {v : ℕ} (F A : Graph v) (sz : 2 ≤ A.card) {p : ℝ}
    (hp : 0≤p) (hq : p≤1) : coefficient F p A ≤ 1 := by
  classical
  unfold coefficient
  by_cases yes : ∃ τ ∈ triples v, A ⊆ freeEdges F τ
  · obtain ⟨τ,ht,sub⟩ := yes
    rw [Finset.sum_eq_single_of_mem τ ht (fun u hu ne => ?_)]
    · exact (contribution_range F τ A hp hq).2
    · have h : ¬ A ⊆ freeEdges F u := fun a => ne (unique_triangle sz hu ht a sub)
      simp [contribution,h]
  · rw [Finset.sum_eq_zero (fun τ ht => ?_)]
    · norm_num
    · have h : ¬ A ⊆ freeEdges F τ := fun a => yes ⟨τ,ht,a⟩
      simp [contribution,h]

theorem squared_high_terms {v : ℕ} (F B : Graph v) {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    ∑ A ∈ B.powerset, (if 2 ≤ A.card then (coefficient F p A)^2 else 0) ≤ 8*(v:ℝ)^3 := by
  classical
  have each (τ : Vertices v) (ht : τ∈triples v) : ∑ A ∈ B.powerset, contribution F p τ A ≤ 8 := by
    have sub : B.powerset.filter (· ⊆ freeEdges F τ) ⊆ (freeEdges F τ).powerset :=
      fun A h => Finset.mem_powerset.mpr (Finset.mem_filter.mp h).2
    calc
      _ ≤ ∑ A ∈ B.powerset, (if A ⊆ freeEdges F τ then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro A _
        by_cases h : A ⊆ freeEdges F τ
        · simpa [h] using (contribution_range F τ A hp hq).2
        · simp [contribution,h]
      _ = ((B.powerset.filter (· ⊆ freeEdges F τ)).card:ℝ) := by simp
      _ ≤ ((freeEdges F τ).powerset.card:ℝ) := by exact_mod_cast Finset.card_le_card sub
      _ ≤ 8 := by
        rw [Finset.card_powerset]
        exact_mod_cast (show 2^(freeEdges F τ).card ≤ 2^3 by gcongr; exact free_card F ht)
  calc
    _ ≤ ∑ A ∈ B.powerset, coefficient F p A := by
      apply Finset.sum_le_sum
      intro A _
      have n : 0 ≤ coefficient F p A := Finset.sum_nonneg (fun τ _ => (contribution_range F τ A hp hq).1)
      split_ifs with h
      · nlinarith [mul_nonneg n (sub_nonneg.mpr (large_coefficient F A h hp hq))]
      · exact n
    _ = ∑ τ ∈ triples v, ∑ A ∈ B.powerset, contribution F p τ A := by unfold coefficient; rw [Finset.sum_comm]
    _ ≤ ∑ _τ ∈ triples v, (8:ℝ) := Finset.sum_le_sum each
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul,triples,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
      have c : (v.choose 3:ℝ) ≤ (v:ℝ)^3 := by exact_mod_cast Nat.choose_le_pow v 3
      linarith

theorem linear_formula {v : ℕ} (F : Graph v) (e : Vertices v) (p : ℝ) (he : e.card=2) (fr : e∉F) :
    linearError F p e = ∑ τ ∈ star e, (p^((freeEdges F τ).card-1)-p^2) := by
  classical
  have raw : coefficient F p {e} = ∑ τ ∈ star e,p^((freeEdges F τ).card-1) := by
    unfold coefficient star
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro τ _
    simp [contribution,freeEdges,Finset.mem_powersetCard,he,fr]
  simp [linearError,raw,Finset.sum_sub_distrib,star_card he]

theorem linear_bound {v : ℕ} (F : Graph v) (e : Vertices v) {p : ℝ} (hp : 0≤p) (hq : p≤1)
    (he : e.card=2) (fr : e∉F) : 0 ≤ linearError F p e ∧ linearError F p e ≤ (damaged F e).card := by
  classical
  rw [linear_formula F e p he fr]
  have nonneg (τ) (ht : τ∈star e) : 0 ≤ p^((freeEdges F τ).card-1)-p^2 := by
    have bound := free_card F (Finset.mem_filter.mp ht).1
    exact sub_nonneg.mpr (pow_le_pow_of_le_one hp hq (by omega))
  constructor
  · exact Finset.sum_nonneg nonneg
  · calc
      _ ≤ ∑ τ ∈ star e, (if ∃ f ∈ F, f ⊆ τ then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro τ ht
        by_cases damaged : ∃ f ∈ F, f ⊆ τ
        · rw [if_pos damaged]
          have limited : p^((freeEdges F τ).card-1) ≤ 1 := pow_le_one₀ hp hq
          linarith [sq_nonneg p]
        · have same : freeEdges F τ = τ.powersetCard 2 := by
            ext f
            exact ⟨fun h => (Finset.mem_sdiff.mp h).1,
              fun h => Finset.mem_sdiff.mpr ⟨h,fun hF => damaged ⟨f,hF,(Finset.mem_powersetCard.mp h).1⟩⟩⟩
          have size := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
          simp [damaged,same,Finset.card_powersetCard,size]
      _ = _ := by simp [damaged]

end PEqualNP.Outside.L_clb_442.TriangleIncidence

namespace PEqualNP.Outside.L_clb_442.TriangleIncidence
open Finset
open scoped BigOperators

noncomputable def residual {v : ℕ} (F : Graph v) (p : ℝ) (A : Graph v) :=
  coefficient F p A - (if A=∅ then coefficient F p ∅ else 0) -
    (if A.card=1 then ((v-2 : ℕ) : ℝ)*p^2 else 0)

theorem sum_singletons {α : Type*} [DecidableEq α] (B : Finset α) (h : Finset α → ℝ) :
    ∑ A ∈ B.powerset, (if A.card=1 then h A else 0) = ∑ e ∈ B, h {e} := by
  rw [← Finset.sum_filter,← Finset.powersetCard_eq_filter,Finset.powersetCard_one,Finset.sum_map]
  rfl

theorem squared_linear_terms {v : ℕ} (F B : Graph v) (U : Vertices v) {p : ℝ}
    (hp : 0≤p) (hq : p≤1) (forced : ∀ f∈F, f.card=2 ∧ f ⊆ U)
    (basis : ∀ e∈B, e.card=2 ∧ e∉F) :
    ∑ e ∈ B, (linearError F p e)^2 ≤ (U.card:ℝ)^3*v := by
  classical
  let mark := fun e : Vertices v => ∃ x∈e,x∈U
  have comp : B.filter mark ⊆ (pairs v).filter mark := by
    intro e he
    obtain ⟨eb,marked⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(basis e eb).1⟩,marked⟩
  have count := (Finset.card_le_card comp).trans (marked_edge_count U)
  calc
    _ ≤ ∑ e ∈ B, (if mark e then (U.card:ℝ)^2 else 0) := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨edge,free⟩ := basis e he
      obtain ⟨lower,upper⟩ := linear_bound F e hp hq edge free
      obtain ⟨sites,necessary⟩ := damaged_limit F U e forced edge free
      split_ifs with h
      · exact pow_le_pow_left₀ lower (upper.trans (by exact_mod_cast sites)) 2
      · have none : damaged F e=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h' => h (necessary h'))
        simp only [none,Finset.card_empty,Nat.cast_zero] at upper
        simp [le_antisymm upper lower]
    _ = ((B.filter mark).card:ℝ)*(U.card:ℝ)^2 := by rw [← Finset.sum_filter]; simp
    _ ≤ _ := by
      have c : ((B.filter mark).card:ℝ) ≤ (U.card:ℝ)*v := by exact_mod_cast count
      nlinarith [mul_le_mul_of_nonneg_right c (sq_nonneg (U.card:ℝ))]

theorem coefficient_zero_large {v : ℕ} (F A : Graph v) (p : ℝ) (sz : 3 < A.card) :
    residual F p A=0 := by
  have ne : A≠∅ := fun h => by simp [h] at sz
  have none : coefficient F p A=0 := by
    apply Finset.sum_eq_zero
    intro τ ht
    have no : ¬ A ⊆ freeEdges F τ := by
      intro h
      exact Nat.not_lt_of_ge ((Finset.card_le_card h).trans (free_card F ht)) sz
    simp [contribution,no]
  simp [residual,ne,none,show A.card≠1 by omega]

theorem squared_coefficients {v : ℕ} (F B : Graph v) (U : Vertices v) {p : ℝ}
    (hp : 0≤p) (hq : p≤1) (forced : ∀ f∈F, f.card=2 ∧ f ⊆ U)
    (basis : ∀ e∈B, e.card=2 ∧ e∉F) :
    ∑ A ∈ B.powerset, (residual F p A)^2 ≤ (U.card:ℝ)^3*v + 8*(v:ℝ)^3 := by
  have split (A : Graph v) : (residual F p A)^2 =
      (if A.card=1 then (coefficient F p A-((v-2:ℕ):ℝ)*p^2)^2 else 0) +
      (if 2 ≤ A.card then (coefficient F p A)^2 else 0) := by
    by_cases z : A=∅
    · simp [residual,z]
    · have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z)
      by_cases one : A.card=1
      · simp [residual,z,one]
      · simp [residual,z,one,show 2≤A.card by omega]
  simp only [split,Finset.sum_add_distrib,sum_singletons]
  exact add_le_add (squared_linear_terms F B U hp hq forced basis) (squared_high_terms F B hp hq)

theorem weighted_energy {v : ℕ} (F B : Graph v) (U : Vertices v) {p q : ℝ}
    (hp : 0≤p) (hp' : p≤1) (hq : 1 ≤ q) (forced : ∀ f∈F, f.card=2 ∧ f ⊆ U)
    (basis : ∀ e∈B, e.card=2 ∧ e∉F) :
    ∑ A ∈ B.powerset, q^A.card*(residual F p A)^2 ≤ q^3*((U.card:ℝ)^3*v+8*(v:ℝ)^3) := by
  calc
    _ ≤ ∑ A ∈ B.powerset, q^3*(residual F p A)^2 := by
      apply Finset.sum_le_sum
      intro A _
      by_cases sz : A.card ≤ 3
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq sz) (sq_nonneg _)
      · simp [coefficient_zero_large F A p (by omega)]
    _ = q^3*∑ A ∈ B.powerset, (residual F p A)^2 := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (squared_coefficients F B U hp hp' forced basis)
      (pow_nonneg (by linarith) _)

end PEqualNP.Outside.L_clb_442.TriangleIncidence

namespace PEqualNP.Outside.L_clb_442.PlantedTriangleMean
open Finset
open scoped BigOperators

abbrev Graph (v : ℕ) := Finset (Finset (Fin v))
def freeDegree {v : ℕ} (F : Graph v) (τ : Finset (Fin v)) := (τ.powersetCard 2 \ F).card
noncomputable def center {v : ℕ} (F : Graph v) (p : ℝ) : ℝ :=
  ∑ τ ∈ (Finset.univ : Finset (Fin v)).powersetCard 3, p ^ freeDegree F τ

theorem center_rises {v : ℕ} (F : Graph v) (U : Finset (Fin v)) (p q : ℝ)
    (hp : 0 ≤ p) (hpq : p ≤ q) (clean : ∀ e ∈ F, ¬ e ⊆ U) :
    (U.card.choose 3 : ℝ)*(3*p^2*(q-p)) ≤ center F q-center F p := by
  classical
  let all := (Finset.univ : Finset (Fin v)).powersetCard 3
  have sub : U.powersetCard 3 ⊆ all := Finset.powersetCard_mono (Finset.subset_univ _)
  have cub (τ : Finset (Fin v)) (ht : τ ∈ U.powersetCard 3) : freeDegree F τ=3 := by
    obtain ⟨inside,card⟩ := Finset.mem_powersetCard.mp ht
    have eq : τ.powersetCard 2 \ F = τ.powersetCard 2 := by
      ext e
      constructor
      · exact fun h => (Finset.mem_sdiff.mp h).1
      · intro he
        exact Finset.mem_sdiff.mpr ⟨he,fun hF => clean e hF ((Finset.mem_powersetCard.mp he).1.trans inside)⟩
    simp [freeDegree,eq,Finset.card_powersetCard,card]
  have step : 3*p^2*(q-p) ≤ q^3-p^3 := by
    have factor : q^3-p^3-3*p^2*(q-p)=(q-p)^2*(q+2*p) := by ring
    have pos : 0 ≤ (q-p)^2*(q+2*p) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  rw [center,center,← Finset.sum_sub_distrib]
  calc
    _ = ∑ _τ ∈ U.powersetCard 3, 3*p^2*(q-p) := by simp
    _ ≤ ∑ τ ∈ U.powersetCard 3, (q^freeDegree F τ-p^freeDegree F τ) := by
      exact Finset.sum_le_sum (fun τ ht => by rw [cub τ ht]; exact step)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun τ _ _ => sub_nonneg.mpr (pow_le_pow_left₀ hp hpq _))

def planted {v : ℕ} (P : Fin 3 → Finset (Fin v)) : Graph v :=
  ((Finset.univ : Finset (Fin v)).powersetCard 2).filter (fun e => ∃ i, e ⊆ P i)
def outside {v : ℕ} (P : Fin 3 → Finset (Fin v)) := Finset.univ \ Finset.univ.biUnion P

theorem outside_clean {v : ℕ} (P : Fin 3 → Finset (Fin v)) (e : Finset (Fin v)) (h : e ∈ planted P) :
    ¬ e ⊆ outside P := by
  obtain ⟨edge,i,hi⟩ := Finset.mem_filter.mp h
  have hc := (Finset.mem_powersetCard.mp edge).2
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  intro sub
  exact (Finset.mem_sdiff.mp (sub hj)).2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi hj⟩)

theorem outside_card {v k : ℕ} (P : Fin 3 → Finset (Fin v)) (sz : ∀ i, (P i).card=k) :
    v-3*k ≤ (outside P).card := by
  have bound := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin 3)) P k (fun i _ => (sz i).le)
  simp only [Finset.card_univ,Fintype.card_fin] at bound
  simp only [outside,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  omega

theorem planted_small {v k : ℕ} {c : ℝ} (hk : (k:ℝ)^3 ≤ c*(v:ℝ)^2) (hv : 216*c ≤ v) :
    6*k ≤ v := by
  by_contra! h
  have larger : (v:ℝ) < 6*(k:ℝ) := by exact_mod_cast h
  have cub := pow_lt_pow_left₀ larger (show 0 ≤ (v:ℝ) by positivity) (by decide : 3 ≠ 0)
  nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg (v:ℝ)),hk]

theorem choose_three_lower {n v : ℕ} (hv : 12 ≤ v) (hn : v ≤ 2*n) :
    (v:ℝ)^3/162 ≤ (n.choose 3 : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have h1 : (v:ℝ)/3 ≤ (n:ℝ) := by
    have z : v ≤ 3*n := by omega
    have : (v:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast z
    linarith
  have h2 : (v:ℝ)/3 ≤ (n:ℝ)-1 := by
    have z : v+3 ≤ 3*n := by omega
    have : (v:ℝ)+3 ≤ 3*(n:ℝ) := by exact_mod_cast z
    linarith
  have h3 : (v:ℝ)/3 ≤ (n:ℝ)-2 := by
    have z : v+6 ≤ 3*n := by omega
    have : (v:ℝ)+6 ≤ 3*(n:ℝ) := by exact_mod_cast z
    linarith
  have prod : ((v:ℝ)/3)^3 ≤ ((n:ℝ)-2)*((n:ℝ)-1)*n := by
    have nz : 0 ≤ (v:ℝ)/3 := by positivity
    have pair := mul_le_mul h3 h2 nz (nz.trans h3)
    have triple := mul_le_mul pair h1 nz (mul_nonneg (nz.trans h3) (nz.trans h2))
    convert triple using 1 <;> ring
  have eq := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp [Nat.descFactorial_succ,Nat.factorial] at eq
  have real_eq : ((n:ℝ)-2)*(((n:ℝ)-1)*n) = 6*(n.choose 3 : ℝ) := by
    have h : ((n-2:ℕ):ℝ)*(((n-1:ℕ):ℝ)*(n:ℝ))=6*(n.choose 3 : ℝ) := by exact_mod_cast eq
    simpa [Nat.cast_sub hn2,Nat.cast_sub (by omega : 1 ≤ n)] using h
  nlinarith

def background {v : ℕ} (P : Fin 3 → Finset (Fin v)) : Graph v :=
  ((Finset.univ : Finset (Fin v)).powersetCard 2) \ planted P

theorem background_bounds {v k : ℕ} (P : Fin 3 → Finset (Fin v)) (sz : ∀ i, (P i).card=k)
    (hv : 12 ≤ v) (small : 6*k ≤ v) : 0 < (background P).card ∧ (background P).card ≤ v^2 := by
  have out := outside_card P sz
  have emb : (outside P).powersetCard 2 ⊆ background P := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨Finset.powersetCard_mono (Finset.subset_univ _) he,
      fun hf => outside_clean P e hf (Finset.mem_powersetCard.mp he).1⟩
  have enough : 2 ≤ (outside P).card := by omega
  have lb := Finset.card_le_card emb
  rw [Finset.card_powersetCard] at lb
  have ub := Finset.card_le_card (show background P ⊆ (Finset.univ : Finset (Fin v)).powersetCard 2 from Finset.sdiff_subset)
  simp only [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] at ub
  exact ⟨(Nat.choose_pos enough).trans_le lb, ub.trans (Nat.choose_le_pow _ _)⟩

theorem slice_slope {v k : ℕ} (P : Fin 3 → Finset (Fin v)) (sz : ∀ i, (P i).card=k)
    (hv : 12 ≤ v) (small : 6*k ≤ v) (δ : ℝ) (hδ : 0≤δ) (i j : ℕ)
    (inside : δ*(background P).card ≤ (i:ℝ)) (ordered : i≤j) :
    (δ^2*(v:ℝ)/54)*((j:ℝ)-i) ≤
      center (planted P) ((j:ℝ)/(background P).card)-center (planted P) ((i:ℝ)/(background P).card) := by
  let b : ℝ := (background P).card
  let p : ℝ := i/b
  let q : ℝ := j/b
  obtain ⟨bl,bu⟩ := background_bounds P sz hv small
  have hb : 0 < b := by dsimp [b]; exact_mod_cast bl
  have hbv : b ≤ (v:ℝ)^2 := by dsimp [b]; exact_mod_cast bu
  have hp : δ ≤ p := (le_div_iff₀ hb).mpr inside
  have hq : p ≤ q := div_le_div_of_nonneg_right (by exact_mod_cast ordered) hb.le
  have outsideSize := outside_card P sz
  have cl := choose_three_lower (n := (outside P).card) hv (by omega)
  have inc := center_rises (planted P) (outside P) p q (hδ.trans hp) hq (outside_clean P)
  have pc : δ^2 ≤ p^2 := pow_le_pow_left₀ hδ hp 2
  have hV : 0 ≤ (v:ℝ) := by positivity
  have hcb := mul_le_mul_of_nonneg_left hbv (show 0 ≤ δ^2*(v:ℝ)/54 by positivity)
  have hc := mul_le_mul cl (mul_le_mul_of_nonneg_left pc (by norm_num : (0:ℝ) ≤ 3))
    (show 0 ≤ 3*δ^2 by positivity) (by positivity)
  have needed : (δ^2*(v:ℝ)/54)*b ≤ ((outside P).card.choose 3 : ℝ)*(3*p^2) := by nlinarith
  have diff : b*(q-p)=(j:ℝ)-i := by dsimp [p,q]; field_simp
  calc
    _ = ((δ^2*(v:ℝ)/54)*b)*(q-p) := by rw [mul_assoc,diff]
    _ ≤ (((outside P).card.choose 3 : ℝ)*(3*p^2))*(q-p) :=
      mul_le_mul_of_nonneg_right needed (sub_nonneg.mpr hq)
    _ ≤ _ := by simpa only [mul_assoc] using inc

end PEqualNP.Outside.L_clb_442.PlantedTriangleMean

namespace PEqualNP.Outside.L_clb_442.PlantedTriangleSlice
open Finset

abbrev Graph (v : ℕ) := Finset (Finset (Fin v))
def triangles {v : ℕ} (G : Graph v) :=
  (((Finset.univ : Finset (Fin v)).powersetCard 3).filter (fun τ => τ.powersetCard 2 ⊆ G))
def total {v : ℕ} (G : Graph v) : ℝ := (triangles G).card

theorem triangle_mono {v : ℕ} {G G' : Graph v} (h : G ⊆ G') : triangles G ⊆ triangles G' := by
  intro τ hτ
  obtain ⟨sz,sub⟩ := Finset.mem_filter.mp hτ
  exact Finset.mem_filter.mpr ⟨sz,sub.trans h⟩

theorem triangle_deletions {v : ℕ} (F H S : Graph v) (sub : H ⊆ F)
    (edges : ∀ e ∈ F, e.card=2) :
    total (H ∪ S) ≤ total (F ∪ S) ∧
    total (F ∪ S) - total (H ∪ S) ≤ ((F \ H).card : ℝ) * (v-2 : ℕ) := by
  classical
  let star := fun e : Finset (Fin v) => ((Finset.univ : Finset (Fin v)).powersetCard 3).filter (e ⊆ ·)
  have cover : triangles (F ∪ S) \ triangles (H ∪ S) ⊆ (F \ H).biUnion star := by
    intro τ hτ
    obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp hτ
    obtain ⟨size,all⟩ := Finset.mem_filter.mp yes
    have absent : ¬ τ.powersetCard 2 ⊆ H ∪ S := fun hs => no (Finset.mem_filter.mpr ⟨size,hs⟩)
    obtain ⟨e,he,hn⟩ := Finset.not_subset.mp absent
    have hf : e ∈ F := (Finset.mem_union.mp (all he)).resolve_right (fun hs => hn (Finset.mem_union_right H hs))
    refine Finset.mem_biUnion.mpr ⟨e,Finset.mem_sdiff.mpr ⟨hf, fun hh => hn (Finset.mem_union_left S hh)⟩,?_⟩
    exact Finset.mem_filter.mpr ⟨size,(Finset.mem_powersetCard.mp he).1⟩
  have stars (e : Finset (Fin v)) (he : e ∈ F \ H) : (star e).card ≤ v-2 := by
    have sz := edges e (Finset.mem_sdiff.mp he).1
    unfold star
    rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (by omega),sz]
    simp
  have inc := triangle_mono (Finset.union_subset_union sub (show S ⊆ S from fun _ h => h))
  have loss := (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul (F \ H) star (v-2) stars)
  rw [Finset.card_sdiff_of_subset inc] at loss
  have less := Finset.card_le_card inc
  have bound : ((triangles (F ∪ S)).card : ℝ) - (triangles (H ∪ S)).card ≤ ((F \ H).card : ℝ)*(v-2 : ℕ) := by
    have n : (triangles (F ∪ S)).card ≤ (F \ H).card*(v-2)+(triangles (H ∪ S)).card := by omega
    have h : ((triangles (F ∪ S)).card : ℝ) ≤ ((F \ H).card : ℝ)*(v-2 : ℕ)+(triangles (H ∪ S)).card := by exact_mod_cast n
    linarith
  exact ⟨by unfold total; exact_mod_cast less,bound⟩

noncomputable def window (D : Finset ℕ) (m : ℕ → ℝ) (a b : ℝ) : Finset ℕ :=
  D.filter (fun s => a ≤ m s ∧ m s ≤ b)

theorem window_size (D : Finset ℕ) (m : ℕ → ℝ) (g a b : ℝ) (hg : 0<g) (hab : a≤b)
    (slope : ∀ i ∈ D, ∀ j ∈ D, i ≤ j → g*((j : ℝ)-i) ≤ m j-m i) :
    ((window D m a b).card : ℝ) ≤ (b-a)/g + 1 := by
  classical
  let Z := window D m a b
  change (Z.card : ℝ) ≤ _
  by_cases nonempty : Z.Nonempty
  · let lo := Z.min' nonempty
    let hi := Z.max' nonempty
    have hlo : lo ∈ Z := Z.min'_mem _
    have hhi : hi ∈ Z := Z.max'_mem _
    have lo_le : lo ≤ hi := Z.min'_le _ hhi
    have lower := Finset.mem_filter.mp (show lo ∈ window D m a b from hlo)
    have upper := Finset.mem_filter.mp (show hi ∈ window D m a b from hhi)
    have growth := slope lo lower.1 hi upper.1 lo_le
    have sub : Z ⊆ Finset.Icc lo hi := fun s hs => Finset.mem_Icc.mpr ⟨Z.min'_le s hs,Z.le_max' s hs⟩
    have n := Finset.card_le_card sub
    rw [Nat.card_Icc] at n
    have len : (Z.card : ℝ) ≤ (hi : ℝ)+1-lo := by
      have h : (Z.card : ℝ) ≤ ((hi+1-lo : ℕ) : ℝ) := by exact_mod_cast n
      simpa [Nat.cast_sub (by omega : lo≤hi+1)] using h
    have bound : (hi : ℝ) - lo ≤ (b-a)/g := by
      apply (le_div_iff₀ hg).mpr
      rw [mul_comm]
      linarith [lower.2.1,upper.2.2]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
    simpa using (show 0 ≤ (b-a)/g+1 by positivity)

theorem robust_threshold {v : ℕ} (F B : Graph v) (D : Finset ℕ)
    (m : ℕ → ℝ) (R g ε : ℝ) (hR : 0 ≤ R) (hg : 0 < g)
    (edges : ∀ e ∈ F, e.card=2)
    (slope : ∀ i ∈ D, ∀ j ∈ D, i ≤ j → g*((j : ℝ)-i) ≤ m j-m i)
    (tail : ∀ s ∈ D, (((B.powersetCard s).filter (fun S => R < |total (F ∪ S)-m s|)).card : ℝ)
      ≤ ε*(B.card.choose s : ℕ)) (t : ℝ) :
    ∃ Z : Finset ℕ, (Z.card : ℝ) ≤ (2*R+6*(v-2 : ℕ))/g+1 ∧
      ∀ s ∈ D, s ∉ Z →
      ((∀ H : Graph v, H ⊆ F → (F \ H).card ≤ 6 →
        (((B.powersetCard s).filter (fun S => total (H ∪ S) < t)).card : ℝ) ≤ ε*(B.card.choose s : ℕ)) ∨
       (∀ H : Graph v, H ⊆ F → (F \ H).card ≤ 6 →
        (((B.powersetCard s).filter (fun S => t ≤ total (H ∪ S))).card : ℝ) ≤ ε*(B.card.choose s : ℕ))) := by
  classical
  let Δ : ℝ := 6*(v-2 : ℕ)
  have hd : 0 ≤ Δ := by dsimp [Δ]; positivity
  refine ⟨window D m (t-R) (t+R+Δ),?_,?_⟩
  · have h := window_size D m g (t-R) (t+R+Δ) hg (by linarith) slope
    convert h using 1 <;> dsimp [Δ] <;> ring
  intro s hs outside
  have separate : m s < t-R ∨ t+R+Δ < m s := by
    by_contra! near
    exact outside (Finset.mem_filter.mpr ⟨hs,near⟩)
  rcases separate with below|above
  · right
    intro H hH _
    apply le_trans _ (tail s hs)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro S h
    obtain ⟨ss,hit⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨ss,?_⟩
    have increasing := (triangle_deletions F H S hH edges).1
    linarith [le_abs_self (total (F ∪ S)-m s)]
  · left
    intro H hH six
    apply le_trans _ (tail s hs)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro S h
    obtain ⟨ss,hit⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨ss,?_⟩
    have cost := (triangle_deletions F H S hH edges).2
    have hsix : ((F \ H).card : ℝ) ≤ 6 := by exact_mod_cast six
    have upper : ((F \ H).card : ℝ)*(v-2 : ℕ) ≤ Δ := mul_le_mul_of_nonneg_right hsix (by positivity)
    linarith [neg_le_abs (total (F ∪ S)-m s)]

end PEqualNP.Outside.L_clb_442.PlantedTriangleSlice

namespace PEqualNP.Outside.L_clb_442.TriangleIncidence
open Finset
open scoped BigOperators
open PEqualNP.Outside.L_clb_442.BooleanCubeMoments

noncomputable def monomial {v : ℕ} (p : ℝ) (S A : Graph v) := ∏ e ∈ A, centered p S e

theorem coefficient_empty {v : ℕ} (F : Graph v) (p : ℝ) :
    coefficient F p ∅=PEqualNP.Outside.L_clb_442.PlantedTriangleMean.center F p := by
  simp [coefficient,contribution,freeEdges,triples,PEqualNP.Outside.L_clb_442.PlantedTriangleMean.center,
    PEqualNP.Outside.L_clb_442.PlantedTriangleMean.freeDegree]

theorem triangle_expansion {v : ℕ} (F S : Graph v) (τ : Vertices v) (p : ℝ) :
    ∑ A ∈ (freeEdges F τ).powerset, p^((freeEdges F τ).card-A.card)*monomial p S A =
      (if τ.powersetCard 2 ⊆ F ∪ S then (1:ℝ) else 0) := by
  classical
  let D := freeEdges F τ
  have factors := Finset.prod_add (fun e => centered p S e) (fun _ => p) D
  have expansion : ∑ A ∈ D.powerset, p^(D.card-A.card)*monomial p S A =
      ∏ e ∈ D, (centered p S e+p) := by
    rw [factors]
    apply Finset.sum_congr rfl
    intro A hA
    simp only [Finset.prod_const,Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hA),monomial]
    ring
  change (∑ A ∈ D.powerset, p^(D.card-A.card)*monomial p S A) = _
  rw [expansion]
  by_cases whole : τ.powersetCard 2 ⊆ F∪S
  · rw [if_pos whole]
    apply Finset.prod_eq_one
    intro e he
    have need := Finset.mem_sdiff.mp he
    have present := (Finset.mem_union.mp (whole need.1)).resolve_left need.2
    simp [centered,present]
  · rw [if_neg whole]
    obtain ⟨e,edge,none⟩ := Finset.not_subset.mp whole
    have nf : e∉F := fun h => none (Finset.mem_union_left S h)
    have ns : e∉S := fun h => none (Finset.mem_union_right F h)
    exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨edge,nf⟩ : e∈D) (by simp [centered,ns])

theorem eval_coefficient {v : ℕ} (F B S : Graph v) (p : ℝ)
    (cover : ∀ τ∈triples v, freeEdges F τ ⊆ B) :
    evalPoly p B (coefficient F p) S = PEqualNP.Outside.L_clb_442.PlantedTriangleSlice.total (F ∪ S) := by
  classical
  have row (τ) (ht : τ∈triples v) :
      ∑ A ∈ B.powerset, contribution F p τ A * monomial p S A =
      (if τ.powersetCard 2 ⊆ F∪S then (1:ℝ) else 0) := by
    let D := freeEdges F τ
    have sets : B.powerset.filter (· ⊆ D) = D.powerset := by
      ext A
      simp only [Finset.mem_filter,Finset.mem_powerset]
      exact ⟨And.right,fun h => ⟨h.trans (cover τ ht),h⟩⟩
    rw [← triangle_expansion F S τ p]
    change _ = ∑ A ∈ D.powerset, p^(D.card-A.card)*monomial p S A
    rw [←sets,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : A ⊆ D
    · simp [contribution,D,show A ⊆ freeEdges F τ from h]
    · have : ¬ A ⊆ freeEdges F τ := h
      simp [contribution,this,D]
  calc
    evalPoly p B (coefficient F p) S =
      ∑ τ ∈ triples v, ∑ A ∈ B.powerset, contribution F p τ A * monomial p S A := by
        unfold evalPoly coefficient monomial
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
    _ = ∑ τ ∈ triples v, (if τ.powersetCard 2 ⊆ F∪S then (1:ℝ) else 0) := Finset.sum_congr rfl row
    _ = _ := by simp [PEqualNP.Outside.L_clb_442.PlantedTriangleSlice.total,PEqualNP.Outside.L_clb_442.PlantedTriangleSlice.triangles,triples]

theorem centered_sum {v : ℕ} (B S : Graph v) (p : ℝ) (sub : S ⊆ B)
    (fixedSize : (B.card:ℝ)*p=S.card) : ∑ e ∈ B, centered p S e=0 := by
  have eq : B∩S=S := by ext e; simp only [Finset.mem_inter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  simp [centered,Finset.sum_sub_distrib,eq,fixedSize]

theorem eval_residual {v : ℕ} (F B S : Graph v) (p : ℝ) (sub : S ⊆ B)
    (fixedSize : (B.card:ℝ)*p=S.card) (cover : ∀ τ∈triples v, freeEdges F τ ⊆ B) :
    evalPoly p B (residual F p) S =
      PEqualNP.Outside.L_clb_442.PlantedTriangleSlice.total (F∪S)-PEqualNP.Outside.L_clb_442.PlantedTriangleMean.center F p := by
  classical
  let L : ℝ := ((v-2:ℕ):ℝ)*p^2
  have constantPart : ∑ A ∈ B.powerset, (if A=∅ then coefficient F p ∅ else 0)*monomial p S A
      = coefficient F p ∅ := by simp [ite_mul,monomial]
  have linearPart : ∑ A ∈ B.powerset, (if A.card=1 then L else 0)*monomial p S A = 0 := by
    simp only [ite_mul,zero_mul]
    rw [sum_singletons B (fun A => L*monomial p S A)]
    simp only [monomial,Finset.prod_singleton,← Finset.mul_sum,centered_sum B S p sub fixedSize,mul_zero]
  calc
    _ = evalPoly p B (coefficient F p) S -
         (∑ A ∈ B.powerset, (if A=∅ then coefficient F p ∅ else 0)*monomial p S A) -
          ∑ A ∈ B.powerset, (if A.card=1 then L else 0)*monomial p S A := by
        simp only [evalPoly,residual,L,monomial,sub_mul,Finset.sum_sub_distrib]
    _ = _ := by rw [constantPart,linearPart,sub_zero,coefficient_empty,eval_coefficient F B S p cover]

end PEqualNP.Outside.L_clb_442.TriangleIncidence

namespace PEqualNP.Outside.L_clb_442.SliceConditioning
open Finset
open scoped BigOperators

def weight (n : ℕ) (p : ℝ) (k : ℕ) := p^k * (1-p)^(n-k)
def mass (n : ℕ) (p : ℝ) (k : ℕ) := (n.choose k : ℝ)*weight n p k

theorem mass_nonneg (n k : ℕ) {p : ℝ} (hp : 0≤p) (hq : p≤1) : 0 ≤ mass n p k := by
  unfold mass weight
  exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hq) _))

theorem sum_mass (n : ℕ) (p : ℝ) : ∑ k ∈ Finset.range (n+1), mass n p k = 1 := by
  have h := add_pow p (1-p) n
  rw [show p+(1-p)=1 by ring,one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl (fun k _ => by simp only [mass,weight]; ring)

theorem mass_step (n i : ℕ) (p : ℝ) (hi : i<n) :
    mass n p (i+1) * (((i:ℝ)+1)*(1-p)) = mass n p i * (((n:ℝ)-i)*p) := by
  have c : (n.choose (i+1):ℝ)*((i:ℝ)+1)=(n.choose i:ℝ)*((n:ℝ)-i) := by
    have w := Nat.choose_succ_right_eq n i
    have z : (n.choose (i+1):ℝ)*((i:ℝ)+1)=(n.choose i:ℝ)*((n-i:ℕ):ℝ) := by exact_mod_cast w
    simpa only [Nat.cast_sub hi.le] using z
  have ep : n-i = n-(i+1)+1 := by omega
  unfold mass weight
  rw [ep,pow_succ (1-p),pow_succ p]
  linear_combination (p^i * ((1-p)^(n-(i+1))) * p*(1-p))*c

theorem mode (n k : ℕ) (p : ℝ) (hp : 0<p) (hq : p<1) (hk : k≤n) (mean : (n:ℝ)*p=k) :
    ∀ i ≤ n, mass n p i ≤ mass n p k := by
  have pos (i : ℕ) : 0 < ((i:ℝ)+1)*(1-p) := mul_pos (by positivity) (sub_pos.mpr hq)
  have up (i : ℕ) (hi : i<k) : mass n p i ≤ mass n p (i+1) := by
    have ratio : ((i:ℝ)+1)*(1-p) ≤ ((n:ℝ)-i)*p := by
      have h : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
      nlinarith
    apply (mul_le_mul_iff_left₀ (pos i)).mp
    rw [mass_step n i p (by omega)]
    exact mul_le_mul_of_nonneg_left ratio (mass_nonneg n i hp.le hq.le)
  have down (i : ℕ) (hki : k ≤ i) (hi : i<n) : mass n p (i+1) ≤ mass n p i := by
    have ratio : ((n:ℝ)-i)*p ≤ ((i:ℝ)+1)*(1-p) := by
      have h : (k:ℝ) ≤ i := by exact_mod_cast hki
      nlinarith
    apply (mul_le_mul_iff_left₀ (pos i)).mp
    rw [mass_step n i p hi]
    exact mul_le_mul_of_nonneg_left ratio (mass_nonneg n i hp.le hq.le)
  have before (j : ℕ) (hj : j≤k) : ∀ i≤j, mass n p i ≤ mass n p j := by
    induction j with
    | zero =>
      intro i hi
      obtain rfl : i=0 := by omega
      exact le_rfl
    | succ j ih =>
      intro i hi
      by_cases e : i=j+1
      · subst i; exact le_rfl
      · exact (ih (by omega) i (by omega)).trans (up j (by omega))
  intro i hi
  by_cases low : i≤k
  · exact before k le_rfl i low
  · have after : ∀ d, k+d ≤ n → mass n p (k+d) ≤ mass n p k := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        intro h
        exact (down (k+d) (by omega) (by omega)).trans (ih (by omega))
    simpa [show k+(i-k)=i by omega] using after (i-k) (by omega)

theorem modal_probability (n k : ℕ) (p : ℝ) (hp : 0<p) (hq : p<1) (hk : k≤n)
    (mean : (n:ℝ)*p=k) : 1 ≤ ((n:ℝ)+1)*mass n p k := by
  calc
    1 = ∑ i ∈ Finset.range (n+1), mass n p i := (sum_mass n p).symm
    _ ≤ ∑ _i ∈ Finset.range (n+1), mass n p k := Finset.sum_le_sum fun i hi =>
      mode n k p hp hq hk mean i (by have := Finset.mem_range.mp hi; omega)
    _ = _ := by simp

theorem conditional_count {α : Type*} [DecidableEq α] (B : Finset α)
    (event : Finset α → Prop) [DecidablePred event] (k : ℕ) (p : ℝ)
    (hp : 0<p) (hq : p<1) (hk : k≤B.card) (mean : (B.card:ℝ)*p=k) :
    (((B.powersetCard k).filter event).card : ℝ) ≤
      ((B.card:ℝ)+1)*(B.card.choose k:ℝ)*
        ∑ S ∈ B.powerset.filter event, weight B.card p S.card := by
  classical
  let slice := (B.powersetCard k).filter event
  let prob := ∑ S ∈ B.powerset.filter event, weight B.card p S.card
  have sub : slice ⊆ B.powerset.filter event := by
    intro S h
    obtain ⟨on,yes⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp on).1,yes⟩
  have nonnegative (S : Finset α) : 0 ≤ weight B.card p S.card :=
    mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hq.le) _)
  have part : (slice.card:ℝ)*weight B.card p k ≤ prob := by
    calc
      _ = ∑ _S ∈ slice, weight B.card p k := by simp
      _ = ∑ S ∈ slice, weight B.card p S.card := Finset.sum_congr rfl (fun S h => by
        rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2])
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun S _ _ => nonnegative S)
  have modeBound := modal_probability B.card k p hp hq hk mean
  have coeff : 0 ≤ ((B.card:ℝ)+1)*(B.card.choose k:ℝ) := by positivity
  have both := mul_le_mul_of_nonneg_left part coeff
  have lower := mul_le_mul_of_nonneg_left modeBound (show 0 ≤ (slice.card:ℝ) by positivity)
  change (slice.card:ℝ) ≤ ((B.card:ℝ)+1)*(B.card.choose k:ℝ)*prob
  unfold mass at lower
  nlinarith only [both,lower]

end PEqualNP.Outside.L_clb_442.SliceConditioning

namespace PEqualNP.Outside.L_clb_442.BooleanCubeMoments
open Finset
open scoped BigOperators

theorem slice_tail {α : Type*} [DecidableEq α] (B : Finset α) (s : ℕ) (p R : ℝ)
    (c : Finset α → ℝ) (m : ℕ) (hm : 0 < m) (hR : 0 < R)
    (hp : 0 < p) (hq : p < 1) (hs : s ≤ B.card) (fixedSize : (B.card:ℝ)*p=s)
    (bound : 4*energy (2*(m:ℝ)) B c ≤ R^2) :
    (((B.powersetCard s).filter (fun S => R < |evalPoly p B c S|)).card:ℝ) ≤
      (((B.card:ℝ)+1)/4^m)*(B.card.choose s : ℝ) := by
  classical
  let event := fun S => R < |evalPoly p B c S|
  let prob := ∑ S ∈ B.powerset.filter event, sampleWeight p B S
  let q : ℝ := 2*m
  have part : prob*R^(2*m) ≤ cubeMoment p B c m := by
    calc
      _ = ∑ S ∈ B.powerset.filter event, sampleWeight p B S*R^(2*m) := by dsimp [prob]; rw [Finset.sum_mul]
      _ ≤ ∑ S ∈ B.powerset.filter event, sampleWeight p B S*(evalPoly p B c S)^(2*m) := by
        apply Finset.sum_le_sum
        intro S hS
        have large : R < |evalPoly p B c S| := (Finset.mem_filter.mp hS).2
        have h := pow_le_pow_left₀ hR.le large.le (2*m)
        rw [← abs_pow,abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)] at h
        exact mul_le_mul_of_nonneg_left h (weight_nonneg hp.le hq.le B S)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset event _)
        (fun S _ _ => mul_nonneg (weight_nonneg hp.le hq.le B S) (by rw [pow_mul]; positivity))
  have all := product_even_bound p hp.le hq.le B m hm c
  have epos : 0 ≤ energy q B c := Finset.sum_nonneg fun A _ => mul_nonneg (pow_nonneg (by dsimp [q]; positivity) _) (sq_nonneg _)
  have scaled : prob*4^m ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hR (2*m))).mp
    calc
      _ = (prob*R^(2*m))*4^m := by ring
      _ ≤ (energy q B c)^m*4^m := mul_le_mul_of_nonneg_right (part.trans all) (by positivity)
      _ = (4*energy q B c)^m := by rw [mul_pow,mul_comm]
      _ ≤ (R^2)^m := pow_le_pow_left₀ (by positivity) bound m
      _ = _ := by rw [pow_mul,one_mul]
  have conditional := PEqualNP.Outside.L_clb_442.SliceConditioning.conditional_count B event s p hp hq hs fixedSize
  change (((B.powersetCard s).filter event).card:ℝ) ≤ ((B.card:ℝ)+1)*(B.card.choose s:ℝ)*prob at conditional
  apply conditional.trans
  have pos : 0 < (4:ℝ)^m := by positivity
  have scaled' := (le_div_iff₀ pos).mpr scaled
  have h := mul_le_mul_of_nonneg_left scaled' (show 0 ≤ ((B.card:ℝ)+1)*(B.card.choose s:ℝ) by positivity)
  convert h using 1 <;> ring

end PEqualNP.Outside.L_clb_442.BooleanCubeMoments

namespace PEqualNP.Outside.L_clb_442.PlantedTriangleParameters

noncomputable def width (v : ℕ) : ℝ := Real.sqrt ((v:ℝ)*(Real.log (v:ℝ))^3)
noncomputable def order (v A : ℕ) := ⌈((A:ℝ)+3)*Real.log (v:ℝ)⌉₊
noncomputable def factor (A : ℕ) (c : ℝ) := 2*((2*((A:ℝ)+4))^3*(27*c+8)+1)
noncomputable def radius (v A : ℕ) (c : ℝ) := factor A c * (v:ℝ) * width v

theorem log_one {v : ℕ} (hv : 12 ≤ v) : 1 ≤ Real.log (v:ℝ) := by
  have pos : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
  apply (Real.le_log_iff_exp_le pos).mpr
  have more : (3:ℝ) ≤ v := by exact_mod_cast (show 3≤v by omega)
  exact Real.exp_one_lt_three.le.trans more

theorem width_large {v : ℕ} (hv : 12 ≤ v) : 1 ≤ width v := by
  have high := log_one hv
  have v₁ : (1:ℝ) ≤ v := by exact_mod_cast (show 1≤v by omega)
  have h : 1 ≤ (v:ℝ)*(Real.log (v:ℝ))^3 := one_le_mul_of_one_le_of_one_le v₁ (one_le_pow₀ high)
  exact Real.one_le_sqrt.mpr h

theorem order_bounds {v : ℕ} (hv : 12 ≤ v) (A : ℕ) :
    0 < order v A ∧ (order v A:ℝ) ≤ ((A:ℝ)+4)*Real.log v ∧ (v:ℝ)^(A+3) ≤ (4:ℝ)^order v A := by
  have logBig := log_one hv
  have vPos : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
  have base : 0 ≤ ((A:ℝ)+3)*Real.log (v:ℝ) := mul_nonneg (by positivity) (by linarith)
  have lo : ((A:ℝ)+3)*Real.log (v:ℝ) ≤ order v A := Nat.le_ceil _
  have hi : (order v A:ℝ) < ((A:ℝ)+3)*Real.log (v:ℝ)+1 := Nat.ceil_lt_add_one base
  refine ⟨?_,by nlinarith,?_⟩
  · have h : 0 < (order v A:ℝ) := lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) lo
    exact_mod_cast h
  · calc
      (v:ℝ)^(A+3) = Real.exp (((A:ℝ)+3)*Real.log (v:ℝ)) := by
        rw [show (A:ℝ)+3=((A+3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log vPos]
      _ ≤ Real.exp (order v A:ℝ) := Real.exp_le_exp.mpr lo
      _ = (Real.exp 1)^(order v A) := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _

theorem energy_radius {v A : ℕ} {c : ℝ} (hv : 12 ≤ v) (hc : 0<c) :
    0 < radius v A c ∧
    4*((2*(order v A:ℝ))^3*((27*c+8)*(v:ℝ)^3)) ≤ (radius v A c)^2 := by
  have ln1 := log_one hv
  have ow := (order_bounds hv A).2.1
  have wr := width_large hv
  have vPos : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
  have fp : 0 < factor A c := by unfold factor; positivity
  have widthSq : (width v)^2 = (v:ℝ)*(Real.log (v:ℝ))^3 :=
    Real.sq_sqrt (mul_nonneg vPos.le (pow_nonneg (by linarith) _))
  have cube := pow_le_pow_left₀ (show 0 ≤ 2*(order v A:ℝ) by positivity)
    (mul_le_mul_of_nonneg_left ow (show (0:ℝ) ≤ 2 by norm_num)) 3
  let D : ℝ := (2*((A:ℝ)+4))^3*(27*c+8)
  have db : 4*D ≤ (factor A c)^2 := by
    change 4*D ≤ (2*(D+1))^2
    nlinarith [sq_nonneg (D+1/2)]
  have wp : 0 < width v := by linarith
  refine ⟨mul_pos (mul_pos fp vPos) wp,?_⟩
  calc
    _ ≤ 4*((2*(((A:ℝ)+4)*Real.log v))^3*((27*c+8)*(v:ℝ)^3)) := by gcongr
    _ = 4*D*((v:ℝ)^3*(Real.log v)^3) := by dsimp [D]; ring
    _ ≤ (factor A c)^2*((v:ℝ)^3*(Real.log v)^3) :=
      mul_le_mul_of_nonneg_right db (mul_nonneg (pow_nonneg vPos.le _) (pow_nonneg (by linarith) _))
    _ = _ := by simp only [radius,mul_pow,widthSq]; ring

theorem scaled_tail {v b : ℕ} (hv : 12 ≤ v) (A : ℕ) (hb : b ≤ v^2) :
    ((b:ℝ)+1)/(4:ℝ)^order v A ≤ 2/(v:ℝ)^A := by
  have vOne : (1:ℝ) ≤ v := by exact_mod_cast (show 1≤v by omega)
  have pos : (0:ℝ)<v := by linarith
  have less : (b:ℝ) ≤ (v:ℝ)^2 := by exact_mod_cast hb
  have bound : (b:ℝ)+1 ≤ 2*(v:ℝ)^3 := by
    have h := pow_le_pow_right₀ vOne (by decide : 2≤3)
    nlinarith [one_le_pow₀ (n:=2) vOne]
  apply (div_le_div_iff₀ (by positivity) (pow_pos pos A)).mpr
  calc
    _ ≤ (2*(v:ℝ)^3)*(v:ℝ)^A := mul_le_mul_of_nonneg_right bound (pow_nonneg pos.le _)
    _ = 2*(v:ℝ)^(A+3) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (order_bounds hv A).2.2 (by norm_num)

end PEqualNP.Outside.L_clb_442.PlantedTriangleParameters

namespace PEqualNP.Outside.L_clb_442.PlantedTriangleTheorem
open Finset
open scoped BigOperators
open PEqualNP.Outside.L_clb_442.PlantedTriangleMean (planted background center)
open PEqualNP.Outside.L_clb_442.PlantedTriangleParameters (width order factor radius)
open PEqualNP.Outside.L_clb_442.PlantedTriangleSlice (total)

theorem slice_estimate {v k A s : ℕ} (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c)
    (hv : 12 ≤ v) (small : 6*k ≤ v) (hk : (k:ℝ)^3 ≤ c*(v:ℝ)^2)
    (P : Fin 3 → Finset (Fin v)) (sz : ∀ i, (P i).card=k)
    (lo : δ*(background P).card ≤ (s:ℝ)) (hi : (s:ℝ) ≤ (1-δ)*(background P).card) :
    ((((background P).powersetCard s).filter (fun S => radius v A c <
       |total (planted P∪S)-center (planted P) ((s:ℝ)/(background P).card)|)).card:ℝ)
      ≤ (2/(v:ℝ)^A)*((background P).card.choose s:ℝ) := by
  classical
  let F := planted P
  let B := background P
  let U := Finset.univ.biUnion P
  let p : ℝ := s/(B.card:ℝ)
  let m := order v A
  let q : ℝ := 2*m
  obtain ⟨bpos,bmax⟩ := PlantedTriangleMean.background_bounds P sz hv small
  have bp : (0:ℝ)<B.card := by dsimp [B]; exact_mod_cast bpos
  have hp : 0<p := div_pos (lt_of_lt_of_le (mul_pos hδ bp) lo) bp
  have pUpper : p ≤ 1-δ := (div_le_iff₀ bp).mpr hi
  have pq : p<1 := by linarith
  have sk : s≤B.card := by
    have h : (s:ℝ) ≤ B.card := hi.trans (by nlinarith [mul_nonneg hδ.le bp.le])
    exact_mod_cast h
  have fixed : (B.card:ℝ)*p=s := by dsimp [p]; field_simp
  have forced (e) (he : e∈F) : e.card=2 ∧ e ⊆ U := by
    obtain ⟨pair,i,ei⟩ := Finset.mem_filter.mp he
    exact ⟨(Finset.mem_powersetCard.mp pair).2,fun x hx => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ei hx⟩⟩
  have basis (e) (he : e∈B) : e.card=2 ∧ e∉F := by
    obtain ⟨pair,free⟩ := Finset.mem_sdiff.mp he
    exact ⟨(Finset.mem_powersetCard.mp pair).2,free⟩
  have cover (τ) (_ht : τ∈TriangleIncidence.triples v) : TriangleIncidence.freeEdges F τ ⊆ B := by
    intro e he
    obtain ⟨on,fr⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp on).2⟩,fr⟩
  have marked := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin 3)) P k (fun i _ => (sz i).le)
  simp only [Finset.card_univ,Fintype.card_fin] at marked
  have uc : (U.card:ℝ) ≤ 3*(k:ℝ) := by dsimp [U]; exact_mod_cast marked
  have uc3 := pow_le_pow_left₀ (show 0 ≤ (U.card:ℝ) by positivity) uc 3
  have rowBound : (U.card:ℝ)^3*v+8*(v:ℝ)^3 ≤ (27*c+8)*(v:ℝ)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right uc3 (show 0≤(v:ℝ) by positivity),
      mul_le_mul_of_nonneg_right hk (show 0≤27*(v:ℝ) by positivity)]
  have hm : 0 < m := (PlantedTriangleParameters.order_bounds hv A).1
  have one : 1 ≤ q := by
    dsimp [q]
    have pos : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have all := TriangleIncidence.weighted_energy F B U hp.le pq.le one forced basis
  have norm : 4*BooleanCubeMoments.energy q B (TriangleIncidence.residual F p) ≤ (radius v A c)^2 := by
    calc
      _ ≤ 4*(q^3*((U.card:ℝ)^3*v+8*(v:ℝ)^3)) := mul_le_mul_of_nonneg_left all (by norm_num)
      _ ≤ 4*(q^3*((27*c+8)*(v:ℝ)^3)) := by gcongr
      _ ≤ _ := (PlantedTriangleParameters.energy_radius hv hc).2
  have tail := BooleanCubeMoments.slice_tail B s p (radius v A c) (TriangleIncidence.residual F p) m hm
    (PlantedTriangleParameters.energy_radius hv hc).1 hp pq sk fixed norm
  have same : (B.powersetCard s).filter (fun S => radius v A c < |total (F∪S)-center F p|) =
      (B.powersetCard s).filter (fun S => radius v A c < |BooleanCubeMoments.evalPoly p B (TriangleIncidence.residual F p) S|) := by
    apply Finset.filter_congr
    intro S hS
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hS
    rw [TriangleIncidence.eval_residual F B S p sub (by rw [card]; exact fixed) cover]
  change (((B.powersetCard s).filter (fun S => radius v A c < |total (F∪S)-center F p|)).card:ℝ) ≤ _
  rw [same]
  exact tail.trans (mul_le_mul_of_nonneg_right (PlantedTriangleParameters.scaled_tail hv A bmax) (by positivity))

noncomputable def constant (δ c : ℝ) (A : ℕ) := 3 + (108*factor A c+324)/δ^2

theorem window_bound {v A : ℕ} {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hv : 12 ≤ v) :
    (2*radius v A c+6*((v-2:ℕ):ℝ))/(δ^2*(v:ℝ)/54)+1 ≤ constant δ c A * width v := by
  have vPos : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
  have widthBig := PlantedTriangleParameters.width_large hv
  have cut : ((v-2:ℕ):ℝ) ≤ v := by exact_mod_cast Nat.sub_le v 2
  have vg : 0 < δ^2*(v:ℝ)/54 := by positivity
  have large : 2*radius v A c+6*((v-2:ℕ):ℝ) ≤ (2*factor A c+6)*(v:ℝ)*width v := by
    unfold radius
    nlinarith [mul_le_mul_of_nonneg_left widthBig vPos.le]
  have ratio : (2*radius v A c+6*((v-2:ℕ):ℝ))/(δ^2*(v:ℝ)/54) ≤
      ((108*factor A c+324)/δ^2)*width v := by
    apply (div_le_iff₀ vg).mpr
    convert large using 1 <;> field_simp <;> ring
  unfold constant
  nlinarith

end PEqualNP.Outside.L_clb_442.PlantedTriangleTheorem

namespace PEqualNP.Outside.L_clb_442.PlantedTriangleTheorem
open PEqualNP.Outside.L_clb_442.PlantedTriangleMean (planted background center)
open PEqualNP.Outside.L_clb_442.PlantedTriangleParameters (width order factor radius)
open PEqualNP.Outside.L_clb_442.PlantedTriangleSlice (total)

theorem full : (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ c₀ : ℝ, 0 < c₀ → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ v₀ : ℕ,
  ∀ v : ℕ, v₀ ≤ v → ∀ k : ℕ, (k : ℝ) ^ 3 ≤ c₀ * (v : ℝ) ^ 2 →
  ∀ P : Fin 3 → Finset (Fin v), (∀ i, (P i).card = k) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
  let E : Finset (Finset (Fin v)) := (Finset.univ : Finset (Fin v)).powersetCard 2
  let F : Finset (Finset (Fin v)) := E.filter (fun e => ∃ i, e ⊆ P i)
  let B : Finset (Finset (Fin v)) := E \ F
  let T : Finset (Finset (Fin v)) → ℕ := fun G =>
    (((Finset.univ : Finset (Fin v)).powersetCard 3).filter (fun τ => τ.powersetCard 2 ⊆ G)).card
  ∀ t : ℝ, ∃ Z : Finset ℕ, (Z.card : ℝ) ≤ C * Real.sqrt ((v : ℝ) * Real.log (v : ℝ) ^ 3) ∧
    ∀ s : ℕ, δ * (B.card : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ (1 - δ) * (B.card : ℝ) → s ∉ Z →
      ((∀ H : Finset (Finset (Fin v)), H ⊆ F → (F \ H).card ≤ 6 →
          (((B.powersetCard s).filter (fun S => ((T (H ∪ S) : ℕ) : ℝ) < t)).card : ℝ)
            ≤ C / (v : ℝ) ^ A * ((B.card.choose s : ℕ) : ℝ)) ∨
       (∀ H : Finset (Finset (Fin v)), H ⊆ F → (F \ H).card ≤ 6 →
          (((B.powersetCard s).filter (fun S => t ≤ ((T (H ∪ S) : ℕ) : ℝ))).card : ℝ)
            ≤ C / (v : ℝ) ^ A * ((B.card.choose s : ℕ) : ℝ)))) := by
  intro δ hδ _ c hc A
  let C := constant δ c A
  have factorPos : 0 < factor A c := by unfold PlantedTriangleParameters.factor; positivity
  have big : 2 ≤ C := by
    dsimp [C,constant]
    have z : 0 ≤ (108*factor A c+324)/δ^2 := by positivity
    linarith
  refine ⟨C,by linarith,max 12 ⌈216*c⌉₊,?_⟩
  intro v hv k hk P sizes _
  dsimp only
  intro t
  have v12 : 12 ≤ v := (le_max_left _ _).trans hv
  have vPos : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
  have large : 216*c ≤ (v:ℝ) := (Nat.le_ceil (216*c)).trans
    (by exact_mod_cast ((le_max_right 12 ⌈216*c⌉₊).trans hv))
  have small := PlantedTriangleMean.planted_small hk large
  let F := planted P
  let B := background P
  let D : Finset ℕ := (Finset.range (B.card+1)).filter (fun (s : ℕ) => δ*(B.card:ℝ) ≤ (s:ℝ) ∧ (s:ℝ) ≤ (1-δ)*(B.card:ℝ))
  let means := fun s : ℕ => center F ((s:ℝ)/(B.card:ℝ))
  let g : ℝ := δ^2*(v:ℝ)/54
  have gpos : 0<g := by dsimp [g]; positivity
  have edges (e) (he : e∈F) : e.card=2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  have slope (i : ℕ) (hi : i∈D) (j : ℕ) (_hj : j∈D) (ij : i≤j) : g*((j:ℝ)-i) ≤ means j-means i :=
    PlantedTriangleMean.slice_slope P sizes v12 small δ hδ.le i j (Finset.mem_filter.mp hi).2.1 ij
  have Rpos := (PlantedTriangleParameters.energy_radius (A := A) v12 hc).1
  have cal (s : ℕ) (hs : s∈D) :
      (((B.powersetCard s).filter (fun S => radius v A c < |total (F∪S)-means s|)).card:ℝ) ≤
        (2/(v:ℝ)^A)*(B.card.choose s:ℝ) :=
    slice_estimate δ c hδ hc v12 small hk P sizes (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2
  obtain ⟨Z,size,controls⟩ := PlantedTriangleSlice.robust_threshold F B D means (radius v A c) g (2/(v:ℝ)^A)
    Rpos.le gpos edges slope cal t
  refine ⟨Z,size.trans (window_bound hδ hc v12),?_⟩
  intro s lo hi outside
  have natBound : s ≤ B.card := by
    have h : (s:ℝ) ≤ B.card := (show (s:ℝ) ≤ (1-δ)*(B.card:ℝ) from hi).trans
      (by nlinarith [mul_nonneg hδ.le (show 0≤(B.card:ℝ) by positivity)])
    exact_mod_cast h
  have band : s∈D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),lo,hi⟩
  have enlarge : (2/(v:ℝ)^A)*(B.card.choose s:ℝ) ≤ (C/(v:ℝ)^A)*(B.card.choose s:ℝ) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right big (pow_nonneg vPos.le _)) (by positivity)
  rcases controls s band outside with below|above
  · exact Or.inl (fun H hH six => (below H hH six).trans enlarge)
  · exact Or.inr (fun H hH six => (above H hH six).trans enlarge)

end PEqualNP.Outside.L_clb_442.PlantedTriangleTheorem

theorem PEqualNP.Outside.L_clb_442 : (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ c₀ : ℝ, 0 < c₀ → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ v₀ : ℕ,
  ∀ v : ℕ, v₀ ≤ v → ∀ k : ℕ, (k : ℝ) ^ 3 ≤ c₀ * (v : ℝ) ^ 2 →
  ∀ P : Fin 3 → Finset (Fin v), (∀ i, (P i).card = k) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
  let E : Finset (Finset (Fin v)) := (Finset.univ : Finset (Fin v)).powersetCard 2
  let F : Finset (Finset (Fin v)) := E.filter (fun e => ∃ i, e ⊆ P i)
  let B : Finset (Finset (Fin v)) := E \ F
  let T : Finset (Finset (Fin v)) → ℕ := fun G =>
    (((Finset.univ : Finset (Fin v)).powersetCard 3).filter (fun τ => τ.powersetCard 2 ⊆ G)).card
  ∀ t : ℝ, ∃ Z : Finset ℕ, (Z.card : ℝ) ≤ C * Real.sqrt ((v : ℝ) * Real.log (v : ℝ) ^ 3) ∧
    ∀ s : ℕ, δ * (B.card : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ (1 - δ) * (B.card : ℝ) → s ∉ Z →
      ((∀ H : Finset (Finset (Fin v)), H ⊆ F → (F \ H).card ≤ 6 →
          (((B.powersetCard s).filter (fun S => ((T (H ∪ S) : ℕ) : ℝ) < t)).card : ℝ)
            ≤ C / (v : ℝ) ^ A * ((B.card.choose s : ℕ) : ℝ)) ∨
       (∀ H : Finset (Finset (Fin v)), H ⊆ F → (F \ H).card ≤ 6 →
          (((B.powersetCard s).filter (fun S => t ≤ ((T (H ∪ S) : ℕ) : ℝ))).card : ℝ)
            ≤ C / (v : ℝ) ^ A * ((B.card.choose s : ℕ) : ℝ)))) := PEqualNP.Outside.L_clb_442.PlantedTriangleTheorem.full
