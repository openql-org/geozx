// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const source = fileURLToPath(new URL("../../scripts/authors.mjs", import.meta.url));
const alice = "Fixture Alice <alice@example.invalid>";
const bob = "Fixture Bob <bob@example.invalid>";

function fixture(t, initialize = true) {
  const root = mkdtempSync(join(tmpdir(), "geozx-authors-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  mkdirSync(join(root, "scripts"));
  copyFileSync(source, join(root, "scripts/authors.mjs"));
  const env = { ...process.env };
  // Fixture Git commands must never inherit the caller's repository or config.
  for (const key of Object.keys(env)) if (key.startsWith("GIT_")) delete env[key];
  Object.assign(env, {
    GIT_CONFIG_GLOBAL: "/dev/null",
    GIT_CONFIG_SYSTEM: "/dev/null",
    GIT_AUTHOR_NAME: "Fixture Committer",
    GIT_AUTHOR_EMAIL: "committer@example.invalid",
    GIT_COMMITTER_NAME: "Fixture Committer",
    GIT_COMMITTER_EMAIL: "committer@example.invalid",
  });
  function git(...args) {
    return execFileSync("git", ["-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", ...args], { cwd: root, env, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] });
  }
  if (initialize) git("init", "--quiet", "-b", "fixture");
  return {
    root,
    commit(author) { git("commit", "--quiet", "--allow-empty", "--author", author, "-m", "Fixture contribution"); },
    write(file, text) { writeFileSync(join(root, file), text); },
    read(file) { return readFileSync(join(root, file), "utf8"); },
    exists(file) { return existsSync(join(root, file)); },
    run(...args) { return spawnSync(process.execPath, [join(root, "scripts/authors.mjs"), ...args], { cwd: tmpdir(), env, encoding: "utf8" }); },
  };
}

function succeeds(result) {
  assert.equal(result.error, undefined);
  assert.equal(result.status, 0, result.stdout + result.stderr);
}
function fails(result, message) {
  assert.equal(result.error, undefined);
  assert.equal(result.status, 1, result.stdout + result.stderr);
  assert.match(result.stdout + result.stderr, message);
}
function authorEntries(text) { return text.trimEnd().split("\n").slice(7); }

// Temporary fixture commits never touch the working repository or its author data.
test("generates authors in first-contribution order and remains reproducible", (t) => {
  const f = fixture(t);
  f.commit(bob); f.commit(alice); f.commit(bob);
  f.write(".mailmap", `# Contributors\n\n${alice}\n${bob}\n`);
  succeeds(f.run("--update-authors"));
  const generated = f.read("AUTHORS");
  assert.deepEqual(authorEntries(generated), [bob, alice]);
  assert.match(generated, /contributed to GeoZX/);
  succeeds(f.run("--check-authors"));
  succeeds(f.run("--update-authors"));
  assert.equal(f.read("AUTHORS"), generated);
});

test("requires an explicit mailmap entry for every history author", (t) => {
  const f = fixture(t); f.commit(alice);
  fails(f.run(), /not included in the \.mailmap/);
  assert.equal(f.exists("AUTHORS"), false);
});

test("sorts mailmap entries, preserves the header, and fails until rerun", (t) => {
  const f = fixture(t); f.commit(alice); f.commit(bob);
  f.write(".mailmap", `# Contributors\n# Keep this header\n\n${bob}\n${alice}\n`);
  fails(f.run(), /mailmap file was reordered/);
  assert.equal(f.read(".mailmap"), `# Contributors\n# Keep this header\n\n${alice}\n${bob}\n`);
  succeeds(f.run());
});

test("canonicalizes aliases through Git mailmap without duplicate authors", (t) => {
  const f = fixture(t);
  const alias = "Fixture Earlier Name <earlier@example.invalid>";
  f.commit(alias); f.commit(alice);
  f.write(".mailmap", [alice, `${alice} ${alias}`].sort().join("\n") + "\n");
  succeeds(f.run("--update-authors"));
  assert.deepEqual(authorEntries(f.read("AUTHORS")), [alice]);
  assert.doesNotMatch(f.read("AUTHORS"), /Earlier Name/);
});

test("ignores bot identities without requiring entries for them", (t) => {
  const f = fixture(t); f.commit("release[bot] <bot@example.invalid>"); f.commit(alice);
  f.write(".mailmap", `${alice}\n`);
  succeeds(f.run("--update-authors"));
  assert.deepEqual(authorEntries(f.read("AUTHORS")), [alice]);
});

test("requires current AUTHORS in release checks but not ordinary checks", (t) => {
  const f = fixture(t); f.commit(alice); f.write(".mailmap", `${alice}\n`);
  succeeds(f.run("--update-authors"));
  f.commit(bob); f.write(".mailmap", `${alice}\n${bob}\n`);
  succeeds(f.run());
  fails(f.run("--check-authors"), /AUTHORS needs updating/);
  succeeds(f.run("--update-authors"));
  succeeds(f.run("--check-authors"));
});

test("rejects AUTHORS entries not represented by the history", (t) => {
  const f = fixture(t); f.commit(alice); f.write(".mailmap", `${alice}\n`);
  succeeds(f.run("--update-authors"));
  f.write("AUTHORS", f.read("AUTHORS") + `${bob}\n`);
  fails(f.run(), /AUTHORS file but not in the history/);
});

test("rejects ambiguous names rather than inventing an author mapping", (t) => {
  const f = fixture(t); f.commit(alice);
  f.write(".mailmap", `  ${alice}\n`);
  fails(f.run(), /Ambiguous names in \.mailmap/);
});

test("reports unreadable or empty history instead of generating fabricated authors", (t) => {
  for (const initialize of [false, true]) {
    const f = fixture(t, initialize);
    fails(f.run("--update-authors"), /git history could not be read/);
    assert.equal(f.exists("AUTHORS"), false);
  }
});
