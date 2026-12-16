/* SPDX-License-Identifier: Apache-2.0 */
(() => {
  "use strict";

  const $ = (selector, root = document) => root.querySelector(selector);
  const $$ = (selector, root = document) => Array.from(root.querySelectorAll(selector));

  const search = $("#q");
  const topic = $("#topic");
  const oracle = $("#oracle");
  const tier = $("#tier");
  const reset = $("#reset");
  const empty = $("#empty");
  const resultLine = $("#result-line");
  const items = $$(".item");
  const tabs = $$(".tab");
  const groups = $$(".group");
  const topicBlocks = $$(".topic-block");
  const topicCards = $$(".topic-card");

  const state = {
    kind: "all",
    query: "",
    topic: "",
    oracle: "",
    tier: "",
  };

  const normalize = (value) =>
    (value || "")
      .toLowerCase()
      .normalize("NFKD")
      .replace(/[\u0300-\u036f]/g, "");

  const KINDS = new Set(["all", "ledger", "package", "dossier"]);

  const hashId = () => {
    const raw = window.location.hash.slice(1);
    try {
      return decodeURIComponent(raw);
    } catch (error) {
      return raw;
    }
  };

  items.forEach((item) => {
    item.searchText = normalize(
      [
        item.dataset.slug,
        item.dataset.kind,
        item.dataset.topic,
        item.dataset.oracle,
        item.dataset.tier,
        item.textContent,
      ].join(" ")
    );
  });

  const prefersReducedMotion = () =>
    window.matchMedia("(prefers-reduced-motion: reduce)").matches;

  function readState() {
    const params = new URLSearchParams(window.location.search);
    state.query = params.get("q") || "";
    const kind = params.get("kind") || "all";
    state.kind = KINDS.has(kind) ? kind : "all";
    state.topic = params.get("topic") || "";
    state.oracle = params.get("oracle") || "";
    state.tier = params.get("tier") || "";
    search.value = state.query;
    topic.value = state.topic;
    oracle.value = state.oracle;
    tier.value = state.tier;
  }

  function writeState() {
    const params = new URLSearchParams();
    if (state.query) params.set("q", state.query);
    if (state.kind !== "all") params.set("kind", state.kind);
    if (state.topic) params.set("topic", state.topic);
    if (state.oracle) params.set("oracle", state.oracle);
    if (state.tier) params.set("tier", state.tier);
    const query = params.toString();
    const hash = window.location.hash;
    const base = window.location.pathname + hash;
    window.history.replaceState(null, "", query ? "?" + query + hash : base);
  }

  function matches(item, ignoreKind) {
    if (!ignoreKind && state.kind !== "all" && item.dataset.kind !== state.kind) {
      return false;
    }
    if (state.topic && item.dataset.topic !== state.topic) return false;
    if (state.oracle && item.dataset.oracle !== state.oracle) return false;
    if (state.tier && item.dataset.tier !== state.tier) return false;
    if (!state.query) return true;
    const tokens = normalize(state.query).split(/\s+/).filter(Boolean);
    return tokens.every((token) => item.searchText.includes(token));
  }

  function apply() {
    const counts = { ledger: 0, package: 0, dossier: 0 };
    let shown = 0;
    items.forEach((item) => {
      const matchesAll = matches(item, true);
      if (matchesAll) counts[item.dataset.kind] += 1;
      const visible =
        matchesAll && (state.kind === "all" || item.dataset.kind === state.kind);
      item.hidden = !visible;
      if (visible) shown += 1;
    });

    topicBlocks.forEach((block) => {
      block.hidden = !$$(".item", block).some((item) => !item.hidden);
    });
    groups.forEach((group) => {
      group.hidden = !$$(".item", group).some((item) => !item.hidden);
    });
    tabs.forEach((tab) => {
      const kind = tab.dataset.kindFilter;
      const count = kind === "all" ? counts.ledger + counts.package + counts.dossier : counts[kind] || 0;
      $(".tab-count", tab).textContent = String(count);
      const active = state.kind === kind;
      tab.classList.toggle("is-active", active);
      tab.setAttribute("aria-pressed", String(active));
    });

    const filtered = Boolean(
      state.query || state.topic || state.oracle || state.tier || state.kind !== "all"
    );
    reset.hidden = !filtered;
    empty.hidden = shown !== 0;
    resultLine.textContent = filtered
      ? `Showing ${shown} of ${items.length} records.`
      : `Showing all ${items.length} records.`;
  }

  function resetAll(write = true) {
    state.kind = "all";
    state.query = "";
    state.topic = "";
    state.oracle = "";
    state.tier = "";
    search.value = "";
    topic.value = "";
    oracle.value = "";
    tier.value = "";
    apply();
    if (write) writeState();
  }

  function openHash() {
    const id = hashId();
    if (!id) return false;
    const item = document.getElementById(id);
    if (!item || !item.classList.contains("item")) return false;
    if (item.hidden) resetAll(false);
    item.open = true;
    item.scrollIntoView({
      block: "center",
      behavior: prefersReducedMotion() ? "auto" : "smooth",
    });
    return true;
  }

  search.addEventListener("input", () => {
    state.query = search.value;
    apply();
    writeState();
  });

  topic.addEventListener("change", () => {
    state.topic = topic.value;
    apply();
    writeState();
  });

  oracle.addEventListener("change", () => {
    state.oracle = oracle.value;
    apply();
    writeState();
  });

  tier.addEventListener("change", () => {
    state.tier = tier.value;
    apply();
    writeState();
  });

  tabs.forEach((tab) => {
    tab.addEventListener("click", () => {
      state.kind = tab.dataset.kindFilter;
      apply();
      writeState();
    });
  });

  topicCards.forEach((card) => {
    card.addEventListener("click", (event) => {
      const value = card.dataset.topicFilter;
      if (!value) return;
      event.preventDefault();
      state.topic = value;
      state.kind = "ledger";
      topic.value = value;
      apply();
      writeState();
      $("#catalog").scrollIntoView({
        block: "start",
        behavior: prefersReducedMotion() ? "auto" : "smooth",
      });
    });
  });

  reset.addEventListener("click", () => resetAll());
  $("#empty-reset").addEventListener("click", () => resetAll());

  document.addEventListener("click", async (event) => {
    const button = event.target.closest("[data-copy]");
    if (!button) return;
    const item = button.closest(".item");
    const permalink = window.location.origin + window.location.pathname + "#" + item.id;
    const citation = item.dataset.cite + " " + permalink;
    try {
      await navigator.clipboard.writeText(citation);
      const label = button.textContent;
      button.textContent = "Copied";
      window.setTimeout(() => {
        button.textContent = label;
      }, 1400);
    } catch (error) {
      window.prompt("Copy citation", citation);
    }
  });

  document.addEventListener("keydown", (event) => {
    const tag = document.activeElement ? document.activeElement.tagName : "";
    if (event.key === "/" && !/^(INPUT|TEXTAREA|SELECT)$/.test(tag)) {
      event.preventDefault();
      search.focus();
    }
    if (event.key === "Escape" && document.activeElement === search) {
      search.value = "";
      state.query = "";
      apply();
      writeState();
      search.blur();
    }
  });

  window.addEventListener("hashchange", () => {
    openHash();
  });

  if (window.location.hash && document.getElementById(hashId())) {
    resetAll(false);
    openHash();
  } else {
    readState();
    apply();
  }
})();
